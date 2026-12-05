import os

outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"

# ============================================================
# THE CORRECTED v4 EMIT: the data-list getD form throughout.
# The lemmas (ProbeMach, top-level):
#   forall_of_range_chunk (P : a -> Bool) (d : a) (l : List a) (a c)
#     (h : (List.range c).all (fun t => P (l.getD (a + t) d)) = true) :
#     forall j, a <= j -> j < a + c -> P (l.getD j d) = true
#   forall_trans (P) (d) (l) (n m) (hnm : n <= m)
#     (h1 : forall j < n, P (l.getD j d) = true)
#     (h2 : forall j, n <= j -> j < m -> P (l.getD j d) = true) :
#     forall j < m, P (l.getD j d) = true
#   all_from_getD_forall (P) (d) (l) :
#     (forall i < l.length, P (l.getD i d) = true) -> l.all P = true
# The v4 predicates are each def's OWN lambda; l is each def's OWN list.
# ============================================================

# The verbatim def lambdas (from B5QDefsPart0-3):
Pe_rest = ("(fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && "
           "((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && "
           "((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && "
           "((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && "
           "((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && "
           "(e.2.getD 5 false == evalRich (restOf6s2 e.1) p6))))))")
Pe_err = "(fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)"
Pe_snd = ("(fun pr => (List.range 5).all (fun k => "
          "evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))")
P63_val = ("(fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && "
           "e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)")

# (final_name, def_name_or_None, list_name, P, total, c, tag)
FAM_SPECS = {
    "B5QFixRestSig": [("restSigOk6s2_true", "restSigOk6s2", "restData6s2", Pe_rest, 6747, 250, "v4rs")],
    "B5QFixF6s2Err": [("F6s2_err_true", "F6s2_err", "Fpairs6s2", Pe_err, 2716, 200, "v4e2")],
    "B5QFixF6s2Snd": [("F6s2_sound_true", "F6s2_sound", "Fpairs6s2", Pe_snd, 2716, 200, "v4s2")],
    "B5QFixF6s3Err": [("F6s3_err_true", "F6s3_err", "Fpairs6s3", Pe_err, 46792, 200, "v4e3")],
    "B5QFixF6s3Snd": [("F6s3_sound_true", "F6s3_sound", "Fpairs6s3", Pe_snd, 46792, 200, "v4s3")],
    "B5QFixF6s3Val": [("F6s3_valid", None, "F6s3idx", P63_val, 46792, 500, "v4v3")],
}

L2_EXHIBIT = """
/-- THE L2 FALSIFIER-AS-THEOREM: the VM diagnostic found 22 cert-correct
2-gate rest reps; the exhibit is the rep at position 577. -/

def l2Ex6s2 : (Nat \u00d7 Nat) \u00d7 List Bool := (restIdx6s2.getD 577 (0, 0), restSig6s2.getD 577 [])

theorem l2Ex6s2_correct : (List.range 5).all (fun k =>
    evalRich (restOf6s2 l2Ex6s2.1) (cert6s2.getD k []) == atB certLab6 k) = true := by
  decide
"""

def emit_chain(f, final_name, def_name, list_name, P, total, c, tag):
    f.write(f"\n/-- THE GETD-INTERVAL CHAIN FOR {final_name} ({total} elements, intervals of {c}). -/\n")
    f.write(f"\ntheorem {tag}_base : forall j : Nat, j < 0 -> {P} ({list_name}.getD j default) = true :=\n"
            f"  fun j hj => absurd hj (Nat.not_lt_zero j)\n")
    prev = f"{tag}_base"
    starts = list(range(0, total, c))
    for a in starts:
        ci = min(c, total - a)
        end = a + ci
        thm = f"{tag}_chunk_{a}"
        f.write(f"\ntheorem {thm} : (List.range {ci}).all (fun t => {P} ({list_name}.getD ({a} + t) default)) = true := by decide\n")
        f.write(f"\ntheorem {tag}_step_{a} : forall j : Nat, {a} <= j -> j < {end} -> {P} ({list_name}.getD j default) = true := by\n"
                f"  exact forall_of_range_chunk {P} default {list_name} {a} {ci} {thm}\n")
        f.write(f"\ntheorem {tag}_chain_{a} : forall j : Nat, j < {end} -> {P} ({list_name}.getD j default) = true := by\n"
                f"  exact forall_trans {P} default {list_name} {a} {end} (Nat.le_add_right {a} {ci}) {prev} {tag}_step_{a}\n")
        prev = f"{tag}_chain_{a}"
    if def_name is not None:
        f.write(f"\ntheorem {final_name} : {def_name} = true := by\n"
                f"  unfold {def_name}\n"
                f"  exact all_from_getD_forall {P} default {list_name} {prev}\n")
    else:
        f.write(f"\ntheorem {final_name} : ({list_name}.all {P}) = true := by\n"
                f"  exact all_from_getD_forall {P} default {list_name} {prev}\n")

for fam, specs in FAM_SPECS.items():
    path = os.path.join(outdir, fam + ".lean")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write("import LeanReceipts.B5QDataDefsAll\n")
        f.write("import LeanReceipts.ProbeMach\n\n")
        f.write(f"/-- {fam}: the getD-interval chain family v4b (the bounded chunk\n"
                "decides, the data-list getD form, the forward forall_trans chaining). -/\n\n")
        f.write("namespace B5Q\n\nopen B5F B5J B5L Step\n\n")
        f.write("set_option maxHeartbeats 100000000\nset_option maxRecDepth 100000\n\n")
        for (final_name, def_name, list_name, P, total, c, tag) in specs:
            emit_chain(f, final_name, def_name, list_name, P, total, c, tag)
        if fam == "B5QFixRestSig":
            f.write(L2_EXHIBIT)
        f.write("\nend B5Q\n")
    print(fam, "written (v4b)")

print("\nALL 6 FAMILY FILES REGENERATED - the data-list getD form throughout.")
