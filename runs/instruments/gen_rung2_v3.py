from pathlib import Path
"""Generate Rung2.lean: the three geometry lemmas as 8-level nested case trees
with the Bool.and_eq_true splits, the covering-contradiction closings, and the
survivor recursions. Each position's surviving literals are those matching BOTH
point-bits (hence also the OFF-bit at that position)."""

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

def emit(name, p1, p2, tgt, doc):
    L.append(f"/-- {doc} -/")
    L.append(f"theorem {name} (c : List Lit)")
    L.append(f"    (h1 : termSat c {bits_list(p1)} = true)")
    L.append(f"    (h2 : termSat c {bits_list(p2)} = true) :")
    L.append(f"    termSat c {bits_list(tgt)} = true := by")
    L.append("  cases c with")
    L.append("  | nil => simp [termSat] at h1 h2")
    L.append("  | cons c0 ct0 =>")
    L.append("    rw [Bool.and_eq_true] at h1 h2 ⊢")

    def rec(i, h1v, h2v, gv, ind):
        if i == 8:
            L.append(ind + "exact h1.1")  # termSat [] [] = true; the last litSat fact closes
            return
        # the goal at this level: litSat c{i} tgt_i ∧ (the tail-goal)
        # the head-literal cases: the covering-contradictions close the wrong ones;
        # the survivors: the lit matches tgt_i (simp [litSat] ✓) and the recursion continues
        L.append(ind + f"cases c{i} with")
        lines_nil = f"simp at {h1v} {h2v}"
        L.append(ind + f"| nil => simp at {h1v} {h2v}")
        branches = []
        for litname, litval in (("zero", F), ("one", T), ("any", None)):
            s1 = lit_sat(litval, p1[i])
            s2 = lit_sat(litval, p2[i])
            branches.append((litname, s1, s2))
        # the survivors: those matching both point-bits
        st = lit_sat(None, tgt[i]) if False else None
        # per branch:
        for litname, litval in (("zero", F), ("one", T), ("any", None)):
            s1 = lit_sat(litval, p1[i])
            s2 = lit_sat(litval, p2[i])
            st = lit_sat(litval, tgt[i])
            fails = []
            if not s1: fails.append(h1v)
            if not s2: fails.append(h2v)
            close = " ".join(fails)
            if close:
                L.append(ind + f"| {litname} => simp at {close}")
            else:
                # the survivor: the lit matches both points' bits AND the tgt's bit ✓
                nh1 = f"{h1v}.2" if i > 0 else h1v
                L.append(ind + f"| {litname} => simp only [litSat] at ⊢")
                rec(i + 1, nh1, h2v, ind + "  ")
    # the emit: restructure — the per-level: the head-lit cases with the covering-contradictions
    # and the survivors advancing BOTH the tail and the hypotheses' tails (h1.2/h2.2 projections)
    def emit2(i, h1v, h2v, ind):
        if i == 8:
            L.append(ind + "exact trivial")
            return
        cv, ctv = f"c{i}", f"ct{i}"
        L.append(ind + f"cases {ctv} with")
        L.append(ind + f"| nil => simp [termSat] at {h1v} {h2v}")
        L.append(ind + f"| cons {cv} {ctv} =>")
        L.append(ind + f"  rw [Bool.and_eq_true] at {h1v} {h2v} ⊢")
        for litname, litval in (("zero", F), ("one", T), ("any", None)):
            s1 = lit_sat(litval, p1[i])
            s2 = lit_sat(litval, p2[i])
            fails = []
            if not s1: fails.append(h1v)
            if not s2: fails.append(h2v)
            close = " ".join(fails)
            if fails:
                L.append(ind + f"  | {litname} => simp at {close}")
            else:
                L.append(ind + f"  | {litname} =>")
                emit2(i + 1, h1v + ".2", h2v + ".2", ind + "    ")
    # emit2's structure: the per-level: the cube's head-lit cases; the hypotheses h1v/h2v:
    # (litSat head P-bit ∧ tail-covering) = true — the head-cases: the wrong lits → the
    # covering-failure → contradiction; the survivors: the tail-recursion ✓
    # (the final: termSat [] [] = true → trivial ✓)
    emit2(0, "h1", "h2", "  ")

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

Path(r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Rung2.lean').write_text(header + chr(10).join(L) + chr(10), encoding='utf-8')
print("Rung2.lean generated (3 lemmas, 8-level case trees)")
