"""Generate Rung2.lean's three geometry lemmas: 8-level nested case trees.
Per position: the surviving literals are those matching BOTH point-bits; the excluded
literals close by contradiction (the mismatched hypothesis becomes False)."""
from pathlib import Path

F, T, A = False, True, "any"

def lit_lean(l):
    return {F: "Lit.zero", T: "Lit.one", A: "Lit.any"}[l]

def lit_sat(l, b):
    # litSat lit bit
    if l == A: return True
    return l == b

def gen_lemma(name, p1, p2, tgt, doc):
    lines = []
    lines.append(f"/-- {doc} -/")
    lines.append(f"theorem {name} (c : List Lit)")
    lines.append(f"    (h1 : termSat c [{', '.join('true' if b else 'false' for b in p1)}] = true)")
    lines.append(f"    (h2 : termSat c [{', '.join('true' if b else 'false' for b in p2)}] = true) :")
    lines.append(f"    termSat c [{', '.join('true' if b else 'false' for b in tgt)}] = true := by")
    ind = "  "
    # the nested case tree over the 8 positions
    def rec(i, ct_expr, h1_expr, h2_expr, ind):
        # h_exprs are the CURRENT normalized hypothesis expressions
        if i == 8:
            lines.append(ind + "simp [termSat]")
            return
        lines.append(ind + f"cases {ct_expr} with")
        cvar = f"c{i}"
        tail = f"ct{i}" if i < 7 else "cts"
        lines.append(ind + f"| nil => simp [termSat] at {h1_expr} {h2_expr}")
        # the three literal cases
        for lit in ("zero", "one", "any"):
            litbit = {"zero": False, "one": True, "any": None}[lit]
            # does lit survive? litSat lit p1_i and litSat lit p2_i both true
            s1 = lit_sat(litbit, p1[i])
            s2 = lit_sat(litbit, p2[i])
            n1 = h1_expr.replace(f"termSat {ct_expr}", f"termSat ({lit_lean(litbit)} :: {ct_expr})", 1) if False else None
            # build the unfolded hypothesis forms
            nh1 = f"({lit_lean(litbit)} :: {ct_expr})" if False else None
            if not s1 and not s2:
                lines.append(ind + f"| {lit} => simp [termSat, litSat] at {h1_expr} {h2_expr}")
            elif not s1:
                lines.append(ind + f"| {lit} => simp [termSat, litSat] at {h1_expr}")
            elif not s2:
                lines.append(ind + f"| {lit} => simp [termSat, litSat] at {h2_expr}")
            else:
                # survivor: normalize and recurse
                nh1 = h1_expr.replace(f"termSat {ct_expr} ", f"termSat ({lit_lean(litbit)} :: {ct_expr}) ", 1) if f"termSat {ct_expr} " in h1_expr else h1_expr
                nh2 = h2_expr.replace(f"termSat {ct_expr} ", f"termSat ({lit_lean(litbit)} :: {ct_expr}) ", 1) if f"termSat {ct_expr} " in h2_expr else h2_expr
                lines.append(ind + f"| {lit} =>")
                rec(i + 1, tail, nh1, nh2, ind + "  ")
        # unused-var cleanup handled by linter warnings (acceptable)
    # the recursive builder needs the point-tails tracked — simpler: pass the FULL lists
    # and use simp's matcher: at each level the goal's list head is concrete.
    # Rewrite: the case tree over c with the hypotheses UNNORMALIZED (simp at each level).
    lines2 = []
    lines2.append(f"theorem {name} (c : List Lit)")
    lines2.append(f"    (h1 : termSat c [{', '.join('true' if b else 'false' for b in p1)}] = true)")
    lines2.append(f"    (h2 : termSat c [{', '.join('true' if b else 'false' for b in p2)}] = true) :")
    lines2.append(f"    termSat c [{', '.join('true' if b else 'false' for b in tgt)}] = true := by")
    def gen_cases(idx, hname1, hname2, ind):
        if idx == 8:
            lines2.append(ind + "simp [termSat]")
            return
        cv = f"c{idx}"
        ctv = f"ct{idx}"
        lines2.append(ind + f"cases {cv} with")
        lines2.append(ind + f"| nil => simp [termSat] at {hname1} {hname2}")
        for lit in ("zero", "one", "any"):
            litb = {"zero": False, "one": True, "any": None}[lit]
            s1 = lit_sat(litb, p1[idx])
            s2 = lit_sat(litb, p2[idx])
            nh1 = f"{hname1}_{'z' if lit=='zero' else ('o' if lit=='one' else 'a')}" if False else f"h{idx}_{lit[0]}"
            # the surviving: normalize the hypothesis at this level
            if not s2 and not s1:
                lines2.append(ind + f"| {lit} => simp [termSat, litSat] at {hname1} {hname2}")
            elif not s1:
                lines2.append(ind + f"| {lit} => simp [termSat, litSat] at {hname1}")
            elif not s2:
                lines2.append(ind + f"| {lit} => simp [termSat, litSat] at {hname2}")
            else:
                nh1 = f"h{idx+1}_{lit}1"
                nh2 = f"h{idx+1}_{lit}2"
                # the sub-case: the cube's remaining literals
                lines2.append(ind + f"| {lit} =>")
                gen_cases(idx + 1, nh1, nh2, ind + "  ")
        # the match's structure: Lit.cons c head-tail — the two-pattern form:
        # (rewritten below by the caller into the cons/nil form)
    # SIMPLER: generate with the pattern | cons cN ctN => per level
    def gen2(idx, cvar, ctvar, h1v, h2v, ind):
        if idx == 8:
            lines2.append(ind + "simp [termSat]")
            return
        lines2.append(ind + f"cases {ctvar} with")
        lines2.append(ind + f"| nil => simp [termSat] at {h1v} {h2v}")
        lines2.append(ind + f"| cons {cvar} {ctvar}next =>".replace("next", ""))
        # hmm — the cons pattern binds the head and tail
        for lit in ("zero", "one", "any"):
            pass
    # FINAL SIMPLE GENERATOR: nested cases on the list, per level 3 literal cases,
    # the hypotheses normalized by simp at each level; the wrong branches close.
    lines3 = []
    lines3.append(f"theorem {name} (c : List Lit)")
    lines3.append(f"    (h1 : termSat c [{', '.join('true' if b else 'false' for b in p1)}] = true)")
    lines3.append(f"    (h2 : termSat c [{', '.join('true' if b else 'false' for b in p2)}] = true) :")
    lines3.append(f"    termSat c [{', '.join('true' if b else 'false' for b in tgt)}] = true := by")
    def emit(idx, cvar, h1v, h2v, ind):
        if idx == 8:
            lines3.append(ind + "simp [termSat]")
            return
        lines3.append(ind + f"cases {cvar} with")
        lines3.append(ind + f"| nil => simp [termSat] at {h1v} {h2v}")
        lines3.append(ind + f"| cons {cvar} ct{idx} =>")
        for lit in ("zero", "one", "any"):
            litb = {"zero": False, "one": True, "any": None}[lit]
            s1 = lit_sat(litb, p1[idx])
            s2 = lit_sat(litb, p2[idx])
            if not s1 and not s2:
                lines3.append(ind + f"| {lit} => simp [termSat, litSat] at {h1v} {h2v}")
            elif not s1:
                lines3.append(ind + f"| {lit} => simp [termSat, litSat] at {h1v}")
            elif not s2:
                lines3.append(ind + f"| {lit} => simp [termSat, litSat] at {h2v}")
            else:
                lines3.append(ind + f"| {lit} =>")
                emit(idx + 1, h1v, h2v, ind + "  ")
    emit(0, "c", "h1", "h2", "  ")

gen_lemma("geo_a_nf", [F,T,F,F,F,F,F,F], [T,F,F,F,F,F,F,F], [F]*8, "GEOMETRY (pair a / NOT-FALSE): a cube covering both contains FALSE.")
gen_lemma("geo_a_a2", [F,T,F,F,F,F,F,F], [T,F,T,F,F,T,F,F], [F]*8, "GEOMETRY (pair a / a2): a cube covering both contains FALSE.")
gen_lemma("geo_nf_a2", [T,F,F,F,F,F,F,F], [T,F,T,F,F,T,F,F], [T,F,T,F,F,F,F,F], "GEOMETRY (pair NOT-FALSE / a2): a cube covering both contains OFF2.")

Path(r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Rung2.lean').write_text(chr(10).join(lines3) + chr(10), encoding='utf-8')
print("Rung2.lean regenerated (3 lemmas, generated case trees)")
