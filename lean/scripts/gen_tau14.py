#!/usr/bin/env python3
"""BR3-c-beta / tau(14) first-instance generator.

Reads the harness's verified bank record/data/weak_dual_pairs_n14.json (rung s=32)
and emits the Lean data fragment + certificate assembly for
LeanReceipts/ReceiptTau14.lean.

Everything emitted is DATA plus kernel-checked lemmas: the ON/OFF classification
is re-checked by `decide` against Statement's parser (satOfBits), the betweenness
triples are re-checked by `btwnOk` computation + the `btwn_of_ok` induction, the
mass is the foldl sum. No solver-trusted numbers. No P vs NP claim.
"""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
JSON_PATH = os.path.join(ROOT, "..", "record", "data", "weak_dual_pairs_n14.json")
OUT_PATH = os.path.join(HERE, "..", "LeanReceipts", "ReceiptTau14.lean")

N = 14
RUNG = "32"
S = 32

with open(JSON_PATH, "r") as fh:
    data = json.load(fh)
rung = data[RUNG]
core = rung["core"]
off = rung["off_points"]
on = rung["on_points"]
triples = rung["triples"]
weights = rung["weights"]

# ---- sanity checks on the bank (fail loudly rather than emit a bad receipt) ----
assert rung["n"] == N and rung["s"] == S
assert rung["mass"] == len(core) == 33
assert all(w == 1 for w in weights.values())
assert set(weights.keys()) == set(core)
assert all(len(x) == N for x in core + off + on)
assert set(core) <= set(on)
assert not (set(on) & set(off))
assert set(on) | set(off) == set(rung["a_set"])
assert len(rung["a_set"]) == len(on) + len(off) == 339
assert rung["pair_coverage"]["covered"] == rung["pair_coverage"]["total"] == len(triples)

def bits(s):
    """Bit string (MSB first, position 0 first) -> Lean List Bool literal."""
    assert len(s) == N
    return "[" + ", ".join("true" if c == "1" else "false" for c in s) + "]"

on_extra = [x for x in on if x not in set(core)]
assert len(on_extra) == len(on) - len(core)

# betweenness + coverage bookkeeping
def btwn(p, q, o):
    return all(oc == pc or oc == qc for pc, qc, oc in zip(p, q, o))

for t in triples:
    assert t["p"] in core and t["q"] in core and t["o"] in off
    assert t["p"] != t["q"]
    assert btwn(t["p"], t["q"], t["o"])

pairmap = {}
for t in triples:
    key = frozenset((t["p"], t["q"]))
    assert key not in pairmap, "duplicate unordered pair in triples"
    pairmap[key] = (t["p"], t["q"], t["o"])

import itertools
allpairs = set(frozenset((a, b)) for a, b in itertools.combinations(core, 2))
assert allpairs <= set(pairmap.keys()), "incomplete pair coverage"

# distinct OFF witnesses, in first-appearance order over the triples
wits = []
seen = set()
for t in triples:
    if t["o"] not in seen:
        seen.add(t["o"])
        wits.append(t["o"])
wit_index = {o: k for k, o in enumerate(wits)}

def emit_list(name, pts, doc):
    out = [f"/-- {doc} -/", f"def {name} : List (List Bool) :="]
    items = ",\n    ".join(bits(x) for x in pts)
    out.append("    [" + items + "]")
    return "\n".join(out)

def emit_rcases_pattern():
    return " | ".join(["rfl"] * len(core))

L = []
A = L.append

A("import LeanReceipts.Statement")
A("import LeanReceipts.WeakDual")
A("import LeanReceipts.BridgeAc0R")
A("import Mathlib.Tactic")
A("")
A("/-!")
A("# ReceiptTau14 — BR3-c-β's first instance: the window-widening receipt at the τ(14) edge")
A("")
A(f"**THE RUNG** (n = {N}, s = {S}): the harness's bank `record/data/weak_dual_pairs_n14.json`,")
A("rung `\"32\"`, whose verdict is")
A("")
A(f"> {rung['verdict']}")
A("")
A(f"> {rung['load_lemma_data_status']}")
A("")
A("The certificate's data (this file's `tau14core`, `tau14off`, `tau14onExtra`, the 528")
A(f"pair-witness triples, keyed to `{len(wits)}` distinct OFF witnesses) is machine-generated from")
A("that bank by the generator `LeanReceipts/scripts/gen_tau14.py` (this file's provenance).")
A("The bank's per-field content:")
A("")
A(f"- `core`: the {len(core)} distinct weight-1 ON core points (the row's `sep` list; the JSON's `weights`")
A("  are uniformly 1 — `tau14wt` is the constant-1 weight function, the mass is their foldl sum).")
A(f"- `off_points`: the {len(off)} OFF members; `on_points`: the {len(on)} ON members (the core is a subset;")
A(f"  the {len(on_extra)} non-core ON members are `tau14onExtra`). The A-set `tau14A` = the union: 339 points.")
A("- `triples`: 528 pair-witness triples `(p, q, o)` — one per unordered pair of distinct core")
A(f"  points (528 = 33 · 32 / 2, COMPLETE coverage), `{len(wits)}` distinct `o`'s, every `o` an OFF member.")
A("")
A("**THE HONESTY (no solver-trusted numbers; no P vs NP claim anywhere):** every generated")
A("fact is re-checked here by the kernel:")
A("- the ON/OFF classification: `satOfBits` (Statement's parser) on every core/OFF member,")
A("  via the `decide`d `.all` checks `tau14_core_on_check` / `tau14_off_check`;")
A("- the betweenness: each triple's `(o == p || o == q)` per-wire check via `btwnOk` computation")
A("  (rfl per pair) + the once-proven `btwn_of_ok` induction into `WeakDual.Btwn`;")
A("- the mass 33: the foldl sum `tau14_mass_eq` (33 weight-1 entries, `decide`d);")
A("- the Nodup of the core, the distinctness, and the OFF-witness membership: `decide`.")
A("")
A("The weak-duality pipeline's pieces 1–4 (BETA-PREP's bank, `WeakDual.lean`) are assembled")
A("into `tau14_cert : WeakDualCert tau14off tau14core tau14wt 32` and then, via")
A("`WeakDual.weak_dual_err_of_cert`, into the S0 receipt `receipt_tau14` (every 32-term DNF errs")
A("on some A-set member — the admissible case through the counting lemma, the non-admissible")
A("case directly on the OFF member it covers). The receipt then rides BR3-b's transport")
A("(`BridgeAc0R.resistsRich_of_resistsC`) to the S2 side: `tau14A` resists every rich AC0")
A("circuit of richSize s on the support-w full-width fragment whenever `s · 2^w = 32` —")
A("the corners `(16,1)`, `(8,2)`, `(4,3)`, `(2,4)`, `(1,5)`. **Filter-level receipts only;")
A("this is a statement about DNFs and circuits on a finite point set, NOT about SAT or")
A("circuits in general — no P = NP claim and no P != NP claim of any kind.**")
A("-/")
A("")
A("set_option maxHeartbeats 100000000")
A("set_option maxRecDepth 100000")
A("set_option linter.unusedVariables false")
A("")
A("/-! ### §0 — the certificate's data (generated from the harness's bank) -/")

A(emit_list("tau14core", core,
    f"The {len(core)}-point ON core (the JSON rung's `core` field, MSB-first bit order — the row's"
    f" sep list; every entry carries weight 1 in the bank's `weights`)."))
A("")
A(emit_list("tau14off", off,
    f"The {len(off)} OFF members (the JSON rung's `off_points`)."))
A("")
A(emit_list("tau14onExtra", on_extra,
    f"The non-core ON members (the JSON rung's `on_points` minus the core)."))
A("")
A("/-- The certificate's A-set: the full 339-point antichecker (the JSON rung's `a_set`). -/")
A("def tau14A : List (List Bool) := tau14core ++ tau14off ++ tau14onExtra")
A("")
A("/-- The weight function: the bank's dual weights are uniformly 1 on the core (the row's")
A("sep list), so the certificate's weight is the constant-1 function — the mass is the core's")
A("cardinality, 33. -/")
A("def tau14wt : List Bool → Nat := fun _ => 1")
A("")

# §1 — the kernel-re-checked facts
A("/-! ### §1 — the certificate's facts, each kernel-checked (`decide` over the generated data) -/")
A("")
A("/-- The core's ON-side check: the parser `satOfBits` is true on all 33 core points -/")
A("def tau14_core_on_check : Bool := tau14core.all (fun a => satOfBits a)")
A("")
A("theorem tau14_core_on_check_true : tau14_core_on_check = true := by decide")
A("")
A("/-- The core is all ON. -/")
A("theorem tau14_core_on : ∀ a ∈ tau14core, satOfBits a = true :=")
A("  fun a ha => List.all_eq_true.mp tau14_core_on_check_true a ha")
A("")
A("/-- The OFF-side check: the parser `satOfBits` is false on all 248 OFF members -/")
A("def tau14_off_check : Bool := tau14off.all (fun o => !satOfBits o)")
A("")
A("theorem tau14_off_check_true : tau14_off_check = true := by decide")
A("")
A("/-- The OFF-side consistency datum. -/")
A("theorem tau14_AllOff : WeakDual.AllOff tau14off := by")
A("  intro o ho")
A("  have h := List.all_eq_true.mp tau14_off_check_true o ho")
A("  cases hb : satOfBits o with")
A("  | false => rfl")
A("  | true => rw [hb] at h; simp at h")
A("")
A("/-- The A-set's uniform width: every member is a 14-bit point. -/")
A("def tau14_unif_check : Bool := tau14A.all (fun a => a.length == 14)")
A("")
A("theorem tau14_unif_check_true : tau14_unif_check = true := by decide")
A("")
A("theorem tau14_unif : ∀ a ∈ tau14A, a.length = 14 := by")
A("  intro a ha")
A("  exact beq_iff_eq.mp (List.all_eq_true.mp tau14_unif_check_true a ha)")
A("")
A("/-- The core carries no duplicate point (decide: 33 distinct 14-bit lists). -/")
A("theorem tau14_core_nodup : tau14core.Nodup := by decide")
A("")
A("/-- The data's cardinalities. -/")
A("theorem tau14_core_length : tau14core.length = 33 := by decide")
A("")
A("theorem tau14_off_length : tau14off.length = 248 := by decide")
A("")
A("theorem tau14_A_length : tau14A.length = 339 := by decide")
A("")
A("/-- The mass: the foldl sum of 33 weight-1 entries — 33 > 32, the rung's edge. -/")
A("theorem tau14_mass_eq : WeakDual.wtMass tau14core tau14wt = 33 := by decide")
A("")
A("/-- The A-set's membership: the core and the OFF side are members by construction -/")
A("theorem tau14_core_mem_A : ∀ a ∈ tau14core, a ∈ tau14A :=")
A("  fun a ha => List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ha)))")
A("")
A("theorem tau14_off_mem_A : ∀ o ∈ tau14off, o ∈ tau14A :=")
A("  fun o ho => List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ho)))")
A("")

# §2 — btwnOk machinery
A("/-! ### §2 — the betweenness machinery: `btwnOk` (the per-wire Bool check) and its induction -/")
A("")
A("/-- The per-wire betweenness check: at each wire, `o` agrees with `p` or with `q`; the")
A("junk arms return `false` (length mismatch — guarded by construction at the instances). -/")
A("def btwnOk : List Bool → List Bool → List Bool → Bool")
A("  | [], [], [] => true")
A("  | p :: ps, q :: qs, o :: os => ((o == p || o == q) && btwnOk ps qs os)")
A("  | _, _, _ => false")
A("")
A("/-- THE BETWEENNESS INDUCTION: a passing `btwnOk` check builds the `WeakDual.Btwn` proof")
A("(each level's `c = a ∨ c = b` from the check's disjunction; proven once, reused at every")
A("pair). -/")
A("theorem btwn_of_ok : ∀ (p q o : List Bool), btwnOk p q o = true → WeakDual.Btwn p q o := by")
A("  intro p")
A("  induction p with")
A("  | nil =>")
A("    intro q o h")
A("    cases q with")
A("    | nil =>")
A("      cases o with")
A("      | nil => exact .nil")
A("      | cons c cs => simp [btwnOk] at h")
A("    | cons b bs =>")
A("      cases o with")
A("      | nil => simp [btwnOk] at h")
A("      | cons c cs => simp [btwnOk] at h")
A("  | cons a as ih =>")
A("    intro q o h")
A("    cases q with")
A("    | nil => simp [btwnOk] at h")
A("    | cons b bs =>")
A("      cases o with")
A("      | nil => simp [btwnOk] at h")
A("      | cons c cs =>")
A("        simp only [btwnOk, Bool.and_eq_true_iff, Bool.or_eq_true_iff, beq_iff_eq] at h")
A("        obtain ⟨hve, hrest⟩ := h")
A("        rcases hve with he | he")
A("        · exact .cons (Or.inl he) (ih _ _ hrest)")
A("        · exact .cons (Or.inr he) (ih _ _ hrest)")
A("")

# §3 — the OFF-witness membership lemmas (one per distinct o)
A(f"/-! ### §3 — the {len(wits)} distinct OFF witnesses, each a member of `tau14off` (`decide`) -/")
A("")
for k, o in enumerate(wits):
    A(f"theorem tau14_wit_mem_{k} : {bits(o)} ∈ tau14off := by decide")
A("")

# §4 — the pairwise lemma
A("/-! ### §4 — THE PAIRWISE-WITNESS LEMMA (piece 3's data, kernel-checked here): every distinct")
A("core pair carries its OFF witness inside the co-cube — the 528-triple coverage, peeled by")
A("case analysis over the 33-point core (33 × 33 branches; the diagonal is `p ≠ q`'s absurd,")
A("each off-diagonal leaf is its triple: the `rfl` computes `btwnOk` on the concrete lists) -/")
A("")
A("theorem tau14_pairwise : ∀ p ∈ tau14core, ∀ q ∈ tau14core, p ≠ q → ∃ o ∈ tau14off, WeakDual.Btwn p q o :=")
A("  by")
A("  intro p hp")
A("  simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hp")
A(f"  rcases hp with {emit_rcases_pattern()}")
for i, ci in enumerate(core):
    A("  · intro q hq hpne")
    A("    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq")
    A(f"    rcases hq with {emit_rcases_pattern()}")
    for j, cj in enumerate(core):
        if i == j:
            A("    · exact absurd rfl hpne")
        else:
            key = frozenset((ci, cj))
            p_, q_, o_ = pairmap[key]
            k = wit_index[o_]
            A(f"    · exact ⟨{bits(o_)}, tau14_wit_mem_{k}, btwn_of_ok _ _ _ rfl⟩")
A("")

# §5 — the certificate + the S0 receipt
A("/-! ### §5 — THE CERTIFICATE and THE S0 RECEIPT -/")
A("")
A("/-- The assembled weak-duality certificate (the pipeline's pieces 1–4, all kernel-checked). -/")
A("theorem tau14_cert : WeakDual.WeakDualCert tau14off tau14core tau14wt 32 :=")
A("  ⟨tau14_core_on, tau14_core_nodup, fun a _ => Nat.le_refl 1, tau14_pairwise, by")
A("    rw [tau14_mass_eq]")
A("    omega⟩")
A("")
A("/-- **THE τ(14) WINDOW-WIDENING RECEIPT** (the S0 form, at the s = 32 edge): every 32-term")
A("DNF errs on some member of the 339-point A-set. The admissible case rides")
A("`WeakDual.weak_dual_err_of_cert` (the core's mass 33 exceeds the 32-term budget); the")
A("non-admissible case errs directly on the OFF member the offending term covers. -/")
A("theorem receipt_tau14 : ∀ terms : List (List Lit), terms.length = 32 →")
A("    ∃ a ∈ tau14A, dnfVal terms a ≠ satOfBits a :=")
A("  by")
A("  intro terms hlen")
A("  by_cases hadm : ∀ t ∈ terms, WeakDual.admissible t tau14off = true")
A("  · obtain ⟨a, ha, hne⟩ :=")
A("      WeakDual.weak_dual_err_of_cert tau14off tau14core tau14wt 32 tau14_cert terms hlen hadm")
A("    exact ⟨a, tau14_core_mem_A a ha, hne⟩")
A("  · push_neg at hadm")
A("    obtain ⟨t, ht, hnot⟩ := hadm")
A("    simp only [WeakDual.admissible] at hnot")
A("    have hany : tau14off.any (fun o => WeakDual.covers t o) = true := by")
A("      cases hb : tau14off.any (fun o => WeakDual.covers t o) with")
A("      | true => rfl")
A("      | false => rw [hb] at hnot; simp at hnot")
A("    obtain ⟨o, ho, hcov⟩ := List.any_eq_true.mp hany")
A("    have hoff : satOfBits o = false := tau14_AllOff o ho")
A("    refine ⟨o, tau14_off_mem_A o ho, ?_⟩")
A("    have hfire : termSat t o = true := hcov")
A("    have hf : dnfVal terms o = true := List.any_eq_true.mpr ⟨t, ht, hfire⟩")
A("    rw [hf, hoff]")
A("    simp")
A("")
A("/-- The receipt at the banked resistance-clause form (`B5C.ResistsC`, Block5c's third")
A("conjunct — the same shape the transports consume). -/")
A("theorem tau14_resistsC32 : B5C.ResistsC tau14A 32 := receipt_tau14")
A("")

# §6 — the S2 side
A("/-! ### §6 — THE S2 SIDE: the receipt rides BR3-b's transport -/")
A("")
A("/-- The five exact corners `s · 2^w = 32` (`BridgeAc0R.resistsRich_of_resistsC`): `tau14A`")
A("resists every rich AC0 circuit of richSize `s` on the support-`w` full-width fragment at")
A(f"width {N}. The flattening's price `s · 2^w` hits the receipt's 32 exactly at each corner")
A("— no down-monotonicity needed. -/")
A("theorem tau14_rich_16_1 : ResistsRich tau14A 16 1 14 :=")
A("  resistsRich_of_resistsC 14 tau14A 16 1 tau14_unif tau14_resistsC32")
A("")
A("theorem tau14_rich_8_2 : ResistsRich tau14A 8 2 14 :=")
A("  resistsRich_of_resistsC 14 tau14A 8 2 tau14_unif tau14_resistsC32")
A("")
A("theorem tau14_rich_4_3 : ResistsRich tau14A 4 3 14 :=")
A("  resistsRich_of_resistsC 14 tau14A 4 3 tau14_unif tau14_resistsC32")
A("")
A("theorem tau14_rich_2_4 : ResistsRich tau14A 2 4 14 :=")
A("  resistsRich_of_resistsC 14 tau14A 2 4 tau14_unif tau14_resistsC32")
A("")
A("theorem tau14_rich_1_5 : ResistsRich tau14A 1 5 14 :=")
A("  resistsRich_of_resistsC 14 tau14A 1 5 tau14_unif tau14_resistsC32")
A("")

out = "\n".join(L) + "\n"
with open(OUT_PATH, "w", newline="\n", encoding="utf-8") as fh:
    fh.write(out)
print(f"wrote {OUT_PATH}")
print(f"lines: {out.count(chr(10))}, bytes: {len(out.encode('utf-8'))}")
print(f"core {len(core)}, off {len(off)}, onExtra {len(on_extra)}, triples {len(triples)}, distinct o {len(wits)}")
