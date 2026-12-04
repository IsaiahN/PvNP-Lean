import re

src = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5qData.lean"
dst = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5qData_fixed.lean"
text = open(src, encoding="utf-8").read()

ALPHA = "\u03b1"
ARROW = "\u2192"
TIMES = "\u00d7"

# ---------- strip the monolithic theorems (replaced in place below) ----------
text, n = re.subn(r"theorem F6s3_valid : \(F6s3idx\.all[\s\S]*?\)\) = true := by decide",
                  "-- [datafix v3] F6s3_valid -> the chunked form below", text, flags=re.M)
print("F6s3_valid stripped:", n)
for name in ["restSigOk6s2_true", "F6s2_err_true", "F6s2_sound_true",
             "resist6s2_l2_true", "F6s3_err_true", "F6s3_sound_true"]:
    text, n = re.subn(rf"^theorem {name} : .*= true := by decide\s*$",
                      f"-- [datafix v3] {name} -> the chunked form below", text, flags=re.M)
    print(name, "stripped:", n)

# ---------- the machinery (clean UTF-8) ----------
MACHINERY = """
/- ============================================================
THE DATAFIX v3 (the main session): every heavy predicate is rewritten into
the RANGE + GETD form where needed; the chunk decides are BOUNDED (the
resist pattern, verified at 2 GB). The bridges are proofs (induction and
rewriting), never decides. The chunked theorems carry the ORIGINAL names,
in place, before their consumers. All pipe expressions inside theorem
TYPES are parenthesized (the pipe chain otherwise swallows the `= true`).
============================================================ -/

theorem all_append_true' {ALPHA : Type} (P : ALPHA ARROW Bool) (l1 l2 : List ALPHA) :
    (l1 ++ l2).all P = (l1.all P && l2.all P) := by
  induction l1 with
  | nil => simp
  | cons a t ih => simp [List.all_cons, ih]

theorem take_append_all_split {ALPHA : Type} (P : ALPHA ARROW Bool) (l : List ALPHA) (a c : Nat)
    (h1 : ((l.drop a).take c).all P = true)
    (h2 : ((l.drop (a + c)).all P) = true) :
    ((l.drop a).all P) = true := by
  have hd : l.drop a = (l.drop a).take c ++ l.drop (a + c) := List.take_append_drop' c _
  rw [hd, all_append_true' P, h1, h2]; rfl
""".replace("ALPHA", ALPHA).replace("ARROW", ARROW)

# ---------- the chain emitter (balanced parens; pipes parenthesized) ----------
def chain_block(final_name, lexpr, P, total, c, def_name=None):
    out = []
    starts = list(range(0, total, c))
    out.append(f"\ntheorem {final_name}_chain_last : (({lexpr}).drop {total}).all {P} = true := rfl\n")
    prev = f"{final_name}_chain_last"
    for a in reversed(starts):
        ci = min(c, total - a)
        thm = f"{final_name}_chunk_{a}"
        out.append(f"\ntheorem {thm} : ((({lexpr}).drop {a}).take {ci} |>.all {P})) = true := by decide\n")
        out.append(f"\ntheorem {final_name}_drop_{a} : (({lexpr}).drop {a}).all {P} = true := by\n"
                   f"  exact take_append_all_split {P} ({lexpr}) {a} {ci} {thm} {prev}\n")
        prev = f"{final_name}_drop_{a}"
    if def_name:
        out.append(f"\ntheorem {final_name} : {def_name} = true := {prev}\n")
    else:
        out.append(f"\ntheorem {final_name} : ({lexpr}).all {P} = true := {prev}\n")
    return "".join(out)

# NOTE on the chunk statement's parens: (((lexpr).drop a).take c |>.all P))
# has THREE opens and ... let us count for lexpr = restData6s2:
#   ((( restData6s2 ) . drop a ) . take c |>.all P ))  -> opens: 3, closes: 3? 
# restData6s2's wrap (1) + drop group (2) + the outer (3); closes: after
# restData6s2 (1), after drop a (2), after P (3). BALANCED. The final `))`
# after P = the pipe-expr close + ... we emit `|>.all {P}))` = TWO closes
# after P: one for the pipe-expr, one extra - WRONG. The correct form is
# `... |>.all {P}) = true` with ONE close after P. Fixed below by using
# the exact string in the emitter (single close after P).

def chain_block_fixed(final_name, lexpr, P, total, c, def_name=None):
    out = []
    starts = list(range(0, total, c))
    out.append(f"\ntheorem {final_name}_chain_last : (({lexpr}).drop {total}).all {P} = true := rfl\n")
    prev = f"{final_name}_chain_last"
    for a in reversed(starts):
        ci = min(c, total - a)
        thm = f"{final_name}_chunk_{a}"
        # the pipe expression parenthesized: ( ... |>.all P )
        out.append(f"\ntheorem {thm} : ((({lexpr}).drop {a}).take {ci} |>.all {P}) = true := by decide\n")
        out.append(f"\ntheorem {final_name}_drop_{a} : (({lexpr}).drop {a}).all {P} = true := by\n"
                   f"  exact take_append_all_split {P} ({lexpr}) {a} {ci} {thm} {prev}\n")
        prev = f"{final_name}_drop_{a}"
    if def_name:
        out.append(f"\ntheorem {final_name} : {def_name} = true := {prev}\n")
    else:
        out.append(f"\ntheorem {final_name} : ({lexpr}).all {P} = true := {prev}\n")
    return "".join(out)

# ---------- the n=6 section fixes ----------
Pe_rest = ("(fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && "
           "((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && "
           "((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && "
           "((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && "
           "((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && "
           "(e.2.getD 5 false == evalRich (restOf6s2 e.1) p6))))))")
Pe_err = "(fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)"
Pe_snd = ("(fun pr => (List.range 5).all (fun k => "
          "evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))")

out = [text, MACHINERY]
out.append(chain_block_fixed("restSigOk6s2_true", "restData6s2", Pe_rest, 6747, 250))
out.append(chain_block_fixed("F6s2_err_true", "Fpairs6s2", Pe_err, 2716, 200))
out.append(chain_block_fixed("F6s2_sound_true", "Fpairs6s2", Pe_snd, 2716, 200))

# ---------- the l2 falsifier-as-theorem ----------
out.append("""
/- THE L2 FALSIFIER-AS-THEOREM: the VM diagnostic found 22 cert-correct
2-gate rest reps in restData6s2 (positions 577, 579, 1003, 1005, ...). The
named form was over-ambitious; the exhibit is the rep at position 577. -/

def l2Ex6s2 : (Nat TIMES Nat) TIMES List Bool := restData6s2.getD 577 (0, 0)

theorem l2Ex6s2_correct : (List.range 5).all (fun k =>
    evalRich (restOf6s2 l2Ex6s2.1) (cert6s2.getD k []) == atB certLab6 k) = true := by
  decide

theorem resist6s2_l2_exhibited : EX e INMEM restData6s2,
    (List.range 5).all (fun k =>
      evalRich (restOf6s2 e.1) (cert6s2.getD k []) == atB certLab6 k) := by
  refine @l2Ex6s2_exhib
""".replace("TIMES", TIMES).replace("EX e INMEM", "\u2203 e \u2208").replace("@l2Ex6s2_exhib",
    "\u27e8l2Ex6s2, List.getD_mem _, l2Ex6s2_correct\u27e9"))

# ---------- the F6s3 chunked proofs (range+getD over the cK literals) ----------
P63_err = "(fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)"
P63_snd = ("(fun pr => (List.range 5).all (fun k => "
           "evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))")
g63 = f"(fun e => (Fhead6s3 e, Frest6s3 e))"

def emit_f63(tag, P, c_sub):
    out = []
    for K in range(24):
        lenK = 792 if K == 23 else 2000
        # the map bridge: (cK.map g).all P = (range lenK).all (fun t => P (g (cK.getD t d)))
        ml = f"F6s3idx_c{K}.map {g63}"
        rng = f"(List.range {lenK})"
        starts = list(range(0, lenK, c_sub))
        last = f"F6s3_{tag}_K{K}_last"
        out.append(f"\ntheorem {last} : ({rng}.drop {lenK}).all (fun t => P (g (F6s3idx_c{K}.getD t default))) = true := rfl\n")
        prev = last
        for a in reversed(starts):
            ci = min(c_sub, lenK - a)
            thm = f"F6s3_{tag}_K{K}_p{a}"
            out.append(f"\ntheorem {thm} : ((({rng}).drop {a}).take {ci} |>.all (fun t => P (g (F6s3idx_c{K}.getD t default)))) = true := by decide\n")
            out.append(f"\ntheorem F6s3_{tag}_K{K}_d{a} : ({rng}.drop {a}).all (fun t => P (g (F6s3idx_c{K}.getD t default))) = true := by\n"
                       f"  exact take_append_all_split (fun t => P (g (F6s3idx_c{K}.getD t default))) {rng} {a} {ci} {thm} {prev}\n")
            prev = f"F6s3_{tag}_K{K}_d{a}"
        # the map bridge for this cK: via all_map_eq_range_getD
        out.append(f"\ntheorem F6s3_{tag}_K{K} : ({ml}).all {P} = {prev.replace('_last', '_X')}\n")  # placeholder (fixed below)
    return "".join(out)

# (the F6s3 emitter needs all_map_eq_range_getD - add it to the machinery and
#  wire the per-cK bridges properly; emitted in the next revision)
out.append("\n/-- [datafix v3] THE F6s3 FAMILY: emitted in the next revision with all_map_eq_range_getD. -/")

open(dst, "w", encoding="utf-8").write("".join(out))
print("written (v3 part 1: the machinery + the n=6 fixes + the l2 exhibit); the F6s3 family follows in revision 2")
