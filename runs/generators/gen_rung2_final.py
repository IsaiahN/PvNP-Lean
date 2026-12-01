from pathlib import Path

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

    def rec(i, h1v, h2v, ind):
        if i == 8:
            L.append(ind + "rfl")
            return
        L.append(ind + f"cases ct{i-1} with")
        L.append(ind + f"| nil => simp [termSat] at {h1v} {h2v}")
        L.append(ind + f"| cons c{i} ct{i} =>")
        L.append(ind + f"    simp only [termSat, litSat, Bool.and_eq_true] at {h1v} {h2v} ⊢")
        L.append(ind + f"    cases c{i} with")
        for litname, litval in (("zero", F), ("one", T), ("any", None)):
            s1 = lit_sat(litval, p1[i])
            s2 = lit_sat(litval, p2[i])
            st = lit_sat(litval, tgt[i])
            fails = []
            if not s1: fails.append(f"{h1v}.1")
            if not s2: fails.append(f"{h2v}.1")
            close = " and ".join(fails)
            if fails:
                L.append(ind + f"    | {litname} => simp [litSat] at {close}")
            else:
                L.append(ind + f"    | {litname} => simp only [litSat] at ⊢")
                rec(i + 1, f"{h1v}.2", f"{h2v}.2", ind + "    ")

    rec(1, "h1", "h2", "    ")

emit_lemma("geo_a_nf", [F,T,F,F,F,F,F,F], [T,F,F,F,F,F,F,F], [F]*8,
     "GEOMETRY (pair a / NOT-FALSE): a cube covering both contains FALSE.")
emit_lemma("geo_a_a2", [F,T,F,F,F,F,F,F], [T,F,T,F,F,T,F,F], [F]*8,
     "GEOMETRY (pair a / a2): a cube covering both contains FALSE.")
emit_lemma("geo_nf_a2", [T,F,F,F,F,F,F,F], [T,F,T,F,F,T,F,F], [T,F,T,F,F,F,F,F],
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
