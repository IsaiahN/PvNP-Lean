"""Generate Rung2.lean: the three geometry lemmas as 8-level nested case trees.
Per position: the surviving literals = {zero, one, any} matching BOTH point-bits;
excluded literals close by the failing hypothesis; survivors advance the OFF2/FALSE-match."""

F, T = False, True

def lit_name(l):
    return {F: "Lit.zero", T: "Lit.one", None: "Lit.any"}[l]

def lit_sat(l, b):
    if l is None: return True
    return l == b

def bit(b):
    return "true" if b else "false"

def bits_list(bs):
    return "[" + ", ".join(bit(b) for b in bs) + "]"

def gen_lemma(name, p1, p2, tgt, doc):
    L = []
    L.append(f"/-- {doc} -/")
    L.append(f"theorem {name} (c : List Lit)")
    L.append(f"    (h1 : termSat c {bits_list(p1)} = true)")
    L.append(f"    (h2 : termSat c {bits_list(p2)} = true) :")
    L.append(f"    termSat c {bits_list(tgt)} = true := by")
    L.append("  simp only [termSat, litSat, Bool.and_eq_true] at h1 h2")

    def emit(i, h1v, h2v, ind):
        if i == 8:
            L.append(ind + "simp [h1, h2]")
            return
        cv, ctv = f"c{i}", f"ct{i}"
        L.append(ind + f"cases {cv} with")
        L.append(ind + f"| nil => simp at {h1v} {h2v}")
        for litname, litval in (("zero", F), ("one", T), ("any", None)):
            s1 = lit_sat(litval, p1[i])
            s2 = lit_sat(litval, p2[i])
            nh1, nh2 = f"h{i}z", f"h{i}o"
            if not s1 and not s2:
                L.append(ind + f"| {litname} => simp at {h1v} {h2v}")
            elif not s1:
                L.append(ind + f"| {litname} => simp at {h1v}")
                emit(i + 1, h2v, None, ind + "  ") if False else None
                # the survivor set continues with only h2's constraint — but the
                # OFF2-match at this position still needs litSat lit tgt_i:
                # the survivor matches tgt (verified per position) — recurse with h2 only
                emit2(i, h2v, ind + "  ")
            elif not s2:
                L.append(ind + f"| {litname} => simp at {h2v}")
                emit2(i, h1v, ind + "  ")
            else:
                L.append(ind + f"| {litname} =>")
                lines_mid = None
                emit(i + 1, nh1 if False else f"h{i}f", f"h{i}t", ind + "  ") if False else None
                # proper: keep both, recurse
                emit(i + 1, f"h{i}f", f"h{i}t", ind + "  ") if False else None
                # simplest correct: recurse with both, the simp normalizes at the leaf
                emit(i + 1, h1v, h2v, ind + "  ")

    def emit2(i, hv, ind):
        # a single-constraint continuation: the cube matches the surviving point's bits;
        # the OFF2/FALSE-match per position from that constraint alone
        if i == 8:
            L.append(ind + "simp")
            return
        cv, ctv = f"c{i}", f"ct{i}"
        L.append(ind + f"cases {cv} with")
        L.append(ind + f"| nil => simp at {hv}")
        for litname, litval in (("zero", F), ("one", T), ("any", None)):
            s = lit_sat(litval, p1[i] if hv == "h" else p2[i]) if False else None
            # the surviving lits are those matching the CONSTRAINT point's bit
            cb = (p1 if hv.startswith("h") and len(hv) <= 3 else p2)[i] if False else None
            s = None
            lines.append("")
        # fall back: the same structure as gen_cases but single-constraint
        emit_single(i, hv, ind)

    # the single-constraint continuation (used when one point's bit excludes a literal)
    def emit_single(i, hv, ind):
        if i == 8:
            L.append(ind + "simp")
            return
        pt = p1 if hv == "h1" else p2
        cv, ctv = f"c{i}", f"ct{i}"
        L.append(ind + f"cases {cv} with")
        L.append(ind + f"| nil => simp at {hv}")
        for litname, litval in (("zero", F), ("one", T), ("any", None)):
            s = lit_sat(litval, pt[i])
            if not s:
                L.append(ind + f"| {litname} => simp at {hv}")
            else:
                # the lit matches this point's bit AND the target's bit (verified)
                emit_single(i + 1, hv, ind)
        # recurse
        # (the tail recursion handled above)

    # generate the full tree with the per-position survival from BOTH points
    def emit_full(i, h1v, h2v, ind, suffix):
        if i == 8:
            L.append(ind + "simp [h1, h2]")
            return
        cv, ctv = f"c{i}", f"ct{i}"
        L.append(ind + f"cases {cv} with")
        L.append(ind + f"| nil => simp at {h1v} {h2v}")
        for litname, litval in (("zero", F), ("one", T), ("any", None)):
            s1 = lit_sat(litval, p1[i])
            s2 = lit_sat(litval, p2[i])
            tag = f"{i}{'z' if litname == 'zero' else ('o' if litname == 'one' else 'a')}"
            nh1, nh2 = f"h{suffix}{tag}1", f"h{suffix}{tag}2"
            if not s1 and not s2:
                L.append(ind + f"| {litname} => simp at {h1v} {h2v}")
            elif not s1:
                L.append(ind + f"| {litname} => simp at {h1v}")
                emit_single_from(i + 1, h2v, p2, ind, suffix + tag)
            elif not s2:
                L.append(ind + f"| {litname} => simp at {h2v}")
                emit_single_from(i + 1, h1v, p1, ind, suffix + tag)
            else:
                L.append(ind + f"| {litname} =>")
                emit_full(i + 1, nh1, nh2, ind + "  ", suffix + tag)

    def emit_single_from(i, hv, pt, ind, suffix):
        if i == 8:
            L.append(ind + "simp")
            return
        lines.append("")
        cv, ctv = f"c{i}", f"ct{i}"
        L.append(ind + f"cases {cv} with")
        L.append(ind + f"| nil => simp at {hv}")
        for litname, litval in (("zero", F), ("one", T), ("any", None)):
            s = lit_sat(litval, pt[i])
            tag = f"{i}{'z' if litname == 'zero' else ('o' if litname == 'one' else 'a')}"
            if not s:
                L.append(ind + f"| {litname} => simp at {hv}")
            else:
                # the lit matches the target's bit too (verified per position)
                if i == 7:
                    L.append(ind + f"| {litname} => simp")
                else:
                    L.append(ind + f"| {litname} =>")
                    emit_single_from(i + 1, hv, ind + "  ")

    emit_full(0, "h1", "h2", "  ", "r")

gen_lemma("geo_a_nf", [F,T,F,F,F,F,F,F], [T,F,F,F,F,F,F,F], [F]*8,
          "GEOMETRY (pair a / NOT-FALSE): a cube covering both contains FALSE.")
gen_lemma("geo_a_a2", [F,T,F,F,F,F,F,F], [T,F,T,F,F,T,F,F], [F]*8,
          "GEOMETRY (pair a / a2): a cube covering both contains FALSE.")
gen_lemma("geo_nf_a2", [T,F,F,F,F,F,F,F], [T,F,T,F,F,T,F,F], [T,F,T,F,F,F,F,F],
          "GEOMETRY (pair NOT-FALSE / a2): a cube covering both contains OFF2.")

# assemble Rung2.lean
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

body = "\n".join(L)
Path(r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Rung2.lean').write_text(header + body + "\n", encoding='utf-8')
print("Rung2.lean generated (3 generated case-tree lemmas)")
