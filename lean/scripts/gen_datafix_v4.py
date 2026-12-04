import re

# THE V4 GENERATOR: every heavy theorem as a getD-based interval chain,
# using the PROVEN machinery from ProbeMach.lean (imported).
src = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5qData.lean"
dst = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5qData_fixed.lean"
text = open(src, encoding="utf-8").read()

# ---------- strip the monolithic theorems ----------
text, n = re.subn(r"theorem F6s3_valid : \(F6s3idx\.all[\s\S]*?\)\) = true := by decide",
                  "-- [datafix v4] F6s3_valid -> the getD-interval chain below", text, flags=re.M)
print("F6s3_valid stripped:", n)
for name in ["restSigOk6s2_true", "F6s2_err_true", "F6s2_sound_true",
             "resist6s2_l2_true", "F6s3_err_true", "F6s3_sound_true"]:
    text, n = re.subn(rf"^theorem {name} : .*= true := by decide\s*$",
                      f"-- [datafix v4] {name} -> the getD-interval chain below", text, flags=re.M)
    print(name, "stripped:", n)

# ---------- the plans (the getD-form predicates, the totals, the chunk sizes) ----------
# restSigOk6s2: the pair predicate over the COMPONENT getDs (no zipW!)
Pe_rest = ("(fun j => let idx := restIdx6s2.getD j (0, 0); let sg := restSig6s2.getD j []; "
           "(sg.getD 0 false == evalRich (restOf6s2 idx) (cert6s2.getD 0 [])) && "
           "((sg.getD 1 false == evalRich (restOf6s2 idx) (cert6s2.getD 1 [])) && "
           "((sg.getD 2 false == evalRich (restOf6s2 idx) (cert6s2.getD 2 [])) && "
           "((sg.getD 3 false == evalRich (restOf6s2 idx) (cert6s2.getD 3 [])) && "
           "((sg.getD 4 false == evalRich (restOf6s2 idx) (cert6s2.getD 4 [])) && "
           "(sg.getD 5 false == evalRich (restOf6s2 idx) p6))))))")
Pe_err = ("(fun j => let e := F6s2idx.getD j (0, 0); "
          "evalRich (pairCirc (atG censusClass6 e.1) (restOf6s2 (atP restIdx6s2 e.2)) p6) == true)".replace(") p6)", ") p6"))
Pe_err = ("(fun j => let e := F6s2idx.getD j (0, 0); "
          "evalRich (pairCirc (atG censusClass6 e.1) (restOf6s2 (atP restIdx6s2 e.2))) p6 == true)")
Pe_snd = ("(fun j => let e := F6s2idx.getD j (0, 0); (List.range 5).all (fun k => "
          "evalRich (pairCirc (atG censusClass6 e.1) (restOf6s2 (atP restIdx6s2 e.2))) (cert6s2.getD k []) == atB certLab6 k))")

plans = [
    ("restSigOk6s2_true", "restSigOk6s2", "restData6s2", Pe_rest, 6747, 250),
    ("F6s2_err_true", "F6s2_err", "Fpairs6s2", Pe_err, 2716, 200),
    ("F6s2_sound_true", "F6s2_sound", "Fpairs6s2", Pe_snd, 2716, 200),
]
# F6s3: the per-cK-local getD (the chunks are the cK literals)
Pe63_err = ("(fun j => let e := F6s3idx.getD j (0, 0, 0, 0); "
            "evalRich (pairCirc (Fhead6s3 e) (Frest6s3 e)) p6 == true)")
Pe63_snd = ("(fun j => let e := F6s3idx.getD j (0, 0, 0, 0); (List.range 5).all (fun k => "
            "evalRich (pairCirc (Fhead6s3 e) (Frest6s3 e)) (cert6s2.getD k []) == atB certLab6 k))")
P63_val = ("(fun j => let e := F6s3idx.getD j (0, 0, 0, 0); "
           "e.1 < censusClass6.length && e.2.1 < censusClass6.length && "
           "e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)")

def emit_family(final_name, def_name, list_name, P, total, c, tag):
    """The getD-interval chain: the chunk decides + the getD_forall_split chain +
    the all_from_getD_forall conversion to the original theorem name."""
    out = []
    out.append(f"\n/- THE GETD-INTERVAL CHAIN FOR {final_name} ({total} elements, intervals of {c}). -/")
    # the chunk decides: (List.range c).all (fun t => P (a + t)) — the GLOBAL getD
    starts = list(range(0, total, c))
    # the vacuous last: (List.range (total - total)).all ... = (range 0).all = true (rfl)
    # the chain: from the back via getD_forall_split
    # the base: the empty interval at a = total: (List.range 0).all = true
    out.append(f"\ntheorem {tag}_base : (List.range 0).all (fun t => {P} (0 + t)) = true := rfl\n"
               if False else
               f"\ntheorem {tag}_base : (List.range 0).all (fun t => {P} t) = true := rfl\n")
    prev = f"{tag}_base"
    for a in reversed(starts):
        ci = min(c, total - a)
        thm = f"{tag}_chunk_{a}"
        # the chunk decide: the PREDICATE over the global index (a + t):
        # the emitted P is a fun j => ... (the getD-based predicate) — the chunk
        # decide: (List.range ci).all (fun t => (P_applied) (a + t)) — the P's
        # body uses the getD at its OWN arg — so the chunk is:
        # (List.range ci).all (fun t => (Pe) (a + t)) — the Pe's arg IS the global index.
        out.append(f"\ntheorem {thm} : (List.range {ci}).all (fun t => {P} ({a} + t)) = true := by decide\n")
        out.append(f"\ntheorem {tag}_step_{a} : forall j : Nat, {a} <= j -> j < {a + ci} -> {P} j = true := by\n"
                   f"  exact forall_of_range_chunk {P} default {list_name} {a} {ci} {thm}\n")
        # the interval chain: getD_forall_split P d list total a ci hac h1 h2
        out.append(f"\ntheorem {tag}_chain_{a} : forall j : Nat, j < {total} -> {P} j = true := by\n"
                   f"  exact getD_forall_split {P} default {list_name} {total} {a} {ci} (by omega) {tag}_step_{a} {prev}\n")
        prev = f"{tag}_chain_{a}"
    # the final: all_from_getD_forall P default {list_name} (the chain at a=0)
    out.append(f"\ntheorem {final_name} : {def_name} = true := by\n"
               f"  exact all_from_getD_forall {P} default {list_name} {prev}\n")
    return "".join(out)

# NOTE: the Pe predicates above are the getD-based (fun j => ...) — the chunk
# decide's `(fun t => {P} ({a} + t))` applies Pe to the GLOBAL index ✓.

out = [text,
       "\n/- ============================================================\n"
       "THE DATAFIX v4: every heavy theorem as a getD-based interval chain,\n"
       "using the PROVEN machinery (ProbeMach.lean: all_from_getD_forall,\n"
       "forall_of_range_chunk, getD_forall_split, the split lemmas).\n"
       "The chunk decides are (List.range ci).all (fun t => Pe (a + t)) —\n"
       "the getD-based, element-by-element, bounded (the resist pattern).\n"
       "============================================================ -/\n"
       "import LeanReceipts.ProbeMach\n"]

for final_name, def_name, list_name, P, total, c in plans:
    out.append(emit_family(final_name, def_name, list_name, P, total, c, "v4" + final_name[:6]))

# F6s3: the same via the GLOBAL getD on F6s3idx (the append-chain construction
# is transient per chunk decide — bounded)
out.append(emit_family("F6s3_err_true", "F6s3_err", "F6s3idx", Pe63_err, 46792, 200, "v4f63err"))
out.append(emit_family("F6s3_sound_true", "F6s3_sound", "F6s3idx", Pe63_snd, 46792, 200, "v4f63snd"))
out.append(emit_family("F6s3_valid", "F6s3_valid", "F6s3idx", P63_val, 46792, 500, "v4f63val"))

# ---------- the l2 falsifier-as-theorem ----------
out.append("""
/- THE L2 FALSIFIER-AS-THEOREM: the VM diagnostic found 22 cert-correct
2-gate rest reps in restData6s2 (positions 577, 579, 1003, 1005, ...). The
named form was over-ambitious; the exhibit is the rep at position 577. -/

def l2Ex6s2 : (Nat TIMES Nat) TIMES List Bool := (restIdx6s2.getD 577 (0, 0), restSig6s2.getD 577 [])

theorem l2Ex6s2_correct : (List.range 5).all (fun k =>
    evalRich (restOf6s2 l2Ex6s2.1) (cert6s2.getD k []) == atB certLab6 k) = true := by
  decide
""".replace("TIMES", "\u00d7"))

open(dst, "w", encoding="utf-8").write("".join(out))
print("written", dst)
