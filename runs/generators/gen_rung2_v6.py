"""Generate Rung2.lean: the three geometry lemmas as 8-level nested case trees with the
CORRECT structure: per level — the list-cases (nil/cons), the unfold-split
(simp only [termSat, litSat, Bool.and_eq_true]), the head-literal cases (the wrong
literals contradict the flattened per-position facts), and the tail-recursion with the
h.2 projections."""

F, T = False, True

def lit_lean(l):
    return {F: "Lit.zero", T: "Lit.one", None: "Lit.any"}[l]

def lit_sat(l, b):
    if l is None: return True
    return l == b

def bit(b):
    return "true" if b else "false"

def bits_list(bs):
    return "[" + ", ".join(bit(b) for b in bs) + "]"

L = []

def emit_lemma(name, p1, p2, tgt, doc):
    L.append(f"/-- {doc} -/")
    L.append(f"theorem {name} (c : List Lit)")
    L.append(f"    (h1 : termSat c {bits_list(p1)} = true)")
    L.append(f"    (h2 : termSat c {bits_list(p2)} = true) :")
    L.append(f"    termSat c {bits_list(tgt)} = true := by")
    L.append("  cases c with")
    L.append("  | nil => simp [termSat] at h1 h2")
    L.append("  | cons c0 ct0 =>")
    L.append("    simp only [termSat, litSat, Bool.and_eq_true] at h1 h2 ⊢")
    L.append("    cases c0 with")
    rec(1, "h1", "h2", p1, p2, tgt, "    ")

def rec(i, h1, h2, p1t, p2t, tgtt, ind):
    if i == 8:
        # the base: the empty tails: termSat [] [] = true
        L.append(ind + "rfl")
        return
    L.append(ind + f"cases ct{i-1} with")
    L.append(ind + f"| nil => simp [termSat] at {h1} {h2}")
    L.append(ind + f"| cons c{i} ct{i} =>")
    L.append(ind + f"    simp only [termSat, litSat, Bool.and_eq_true] at {h1} {h2} ⊢")
    L.append(ind + f"    cases c{i} with")
    # the per-literal: the survival = litSat lit p1_i ∧ litSat lit p2_i (the coverings);
    # the survivor also matches tgt_i (the OFF-bit ∈ the points' bits at each position ✓)
    for litname, litval in (("zero", F), ("one", T), ("any", None)):
        s1 = lit_sat(litval, p1t[0])
        s2 = lit_sat(litval, p2t[0])
        st = lit_sat(litval, tgtt[0])
        fails = []
        if not s1: fails.append(f"{h1}.1")
        if not s2: fails.append(f"{h2}.1")
        close = " and ".join(fails)
        if fails:
            L.append(ind + f"    | {litname} => simp [litSat] at {close}")
        else:
            # the survivor: the lit matches both points' bits AND the tgt's bit ✓
            # the recursion: the tails with h1.2/h2.2 (the tail-coverings from the split ✓)
            L.append(ind + f"    | {litname} => simp only [litSat] at ⊢")
            rec(i + 1, f"{h1}.2", f"{h2}.2", ind + "    ")

emit("geo_a_nf", [F,T,F,F,F,F,F,F], [T,F,F,F,F,F,F,F], [F]*8,
     "GEOMETRY (pair a / NOT-FALSE): a cube covering both contains FALSE.")
emit("geo_a_a2", [F,T,F,F,F,F,F,F], [T,F,T,F,F,T,F,F], [F]*8,
     "GEOMETRY (pair a / a2): a cube covering both contains FALSE.")
emit("geo_nf_a2", [T,F,F,F,F,F,F,F], [T,F,T,F,F,T,F,F], [T,F,T,F,F,F,F,F],
     "GEOMETRY (pair NOT-FALSE / a2): a cube covering both contains OFF2.")

header = """import LeanReceipts.Statement

/-!
# RUNG TWO: the 5-point antichecker vs 2-term DNFs — certified by the DUAL argument

All points as explicit 8-element literal lists (no replicate in any statement — simp's
matching is syntactic, and Nat literals never become succ-terms under reducible matching).

The dual certificate: the uniform measure on the 3 ON points (M = 1 — every subcube
avoiding the OFF points covers at most one ON point; total mass 3 > 2). A 2-term DNF
correct on A5 would be a 2-cover of the ON points — covering at most 2. Contradiction.
-/
"""

Path(r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Rung2.lean').write_text(header + "\n".join(L) + "\n", encoding='utf-8')
print("Rung2.lean generated")
emit("geo_a_nf", [F,T,F,F,F,F,F,F], [T,F,F,F,F,F,F,F], [F]*8,
     "GEOMETRY (pair a / NOT-FALSE): a cube covering both contains FALSE.")
emit("geo_a_a2", [F,T,F,F,F,F,F,F], [T,F,T,F,F,T,F,F], [F]*8,
     "GEOMETRY (pair a / a2): a cube covering both contains FALSE.")
emit("geo_nf_a2", [T,F,F,F,F,F,F,F], [T,F,T,F,F,T,F,F], [T,F,T,F,F,F,F,F],
     "GEOMETRY (pair NOT-FALSE / a2): a cube covering both contains OFF2.")

header = """import LeanReceipts.Statement

/-!
# RUNG TWO: the 5-point antichecker vs 2-term DNFs — certified by the DUAL argument

All points as explicit 8-element literal lists (no replicate in any statement — simp's
matching is syntactic, and Nat literals never become succ-terms under reducible matching).

The dual certificate: the uniform measure on the 3 ON points (M = 1 — every subcube
avoiding the OFF points covers at most one ON point; total mass 3 > 2). A 2-term DNF
correct on A5 would be a 2-cover of the ON points — covering at most 2. Contradiction.
-/
"""

Path(r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Rung2.lean').write_text(header + "\n".join(L) + "\n", encoding='utf-8')
print("Rung2.lean generated (3 lemmas, the cases-first flatten-and-project trees)")
