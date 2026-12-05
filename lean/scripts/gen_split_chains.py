import os, sys
sys.stdout.reconfigure(encoding="utf-8")
outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"

Pe_err = "(fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)"
Pe_snd = ("(fun pr => (List.range 5).all (fun k => "
          "evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))")

HDR = ("import LeanReceipts.B5QDataDefsAll\n"
       "import LeanReceipts.ProbeMach\n"
       "import LeanReceipts.B5QInsts\n\n")

SPLITS = [
    # (fam, final_name, def_name, list_name, P, total, c, tag, A)
    ("F6s3Err", "F6s3_err_true", "F6s3_err", "Fpairs6s3", Pe_err, 46792, 200, "v4e3", 23400),
    ("F6s3Snd", "F6s3_sound_true", "F6s3_sound", "Fpairs6s3", Pe_snd, 46792, 200, "v4s3", 23400),
]

CHUNK_IMPORTS = ["B5QFixF6s3ErrC0", "B5QFixF6s3ErrC1", "B5QFixF6s3ErrC2",
                 "B5QFixF6s3ErrC3", "B5QFixF6s3ErrC4", "B5QFixF6s3ErrC5",
                 "B5QFixF6s3SndC0", "B5QFixF6s3SndC1", "B5QFixF6s3SndC2",
                 "B5QFixF6s3SndC3", "B5QFixF6s3SndC4", "B5QFixF6s3SndC5"]
CHUNKS_OF = {"F6s3Err": CHUNK_IMPORTS[:6], "F6s3Snd": CHUNK_IMPORTS[6:]}

for (fam, final_name, def_name, list_name, P, total, c, tag, A) in SPLITS:
    # ---- the B file: the tail threads (a in [A, total)) ----
    mod_b = f"B5QFix{fam}B"
    with open(os.path.join(outdir, mod_b + ".lean"), "w", encoding="utf-8", newline="\n") as f:
        f.write(HDR)
        for cf in CHUNKS_OF[fam]:
            f.write(f"import LeanReceipts.{cf}\n")
        f.write(f"\n-- {mod_b}: the tail threads (the head/tail split at {A}).\n\n")
        f.write("namespace B5Q\n\nopen B5F B5J B5L Step\n\n")
        f.write("set_option maxHeartbeats 1000000000\nset_option maxRecDepth 5000000\n\n")
        starts = list(range(A, total, c))
        prev = None
        for a in reversed(starts):
            ci = min(c, total - a)
            if prev is None:
                f.write(f"theorem {tag}b_chain_{a} : (({list_name}.drop {a}).all {P}) = true := by decide\n\n")
            else:
                f.write(f"theorem {tag}b_chain_{a} : (({list_name}.drop {a}).all {P}) = true := by\n"
                        f"  exact take_append_all_split {P} {list_name} {a} {ci} {tag}_chunk_{a} {prev}\n\n")
            prev = f"{tag}b_chain_{a}"
        f.write("end B5Q\n")
    print(mod_b, "written,", len(starts), "threads")

    # ---- the F file (overwrites the family chain module): the head threads
    #      (a in [0, A)) with the join at A - c importing B ----
    mod_f = f"B5QFix{fam}"
    with open(os.path.join(outdir, mod_f + ".lean"), "w", encoding="utf-8", newline="\n") as f:
        f.write(HDR)
        for cf in CHUNKS_OF[fam]:
            f.write(f"import LeanReceipts.{cf}\n")
        f.write(f"import LeanReceipts.{mod_b}\n")
        f.write(f"\n-- {mod_f}: the head threads + the join at {A} (the head/tail split).\n\n")
        f.write("namespace B5Q\n\nopen B5F B5J B5L Step\n\n")
        f.write("set_option maxHeartbeats 1000000000\nset_option maxRecDepth 5000000\n\n")
        starts = list(range(0, A, c))
        prev = f"{tag}b_chain_{A}"   # the join: the tail's top theorem
        for a in reversed(starts):
            ci = min(c, total - a)
            f.write(f"theorem {tag}f_chain_{a} : (({list_name}.drop {a}).all {P}) = true := by\n"
                    f"  exact take_append_all_split {P} {list_name} {a} {ci} {tag}_chunk_{a} {prev}\n\n")
            prev = f"{tag}f_chain_{a}"
        f.write(f"theorem {final_name} : {def_name} = true := {tag}f_chain_0\n\n")
        f.write("end B5Q\n")
    print(mod_f, "written,", len(starts), "threads + the join + the final")

print("\nTHE SPLIT EMITTED - ErrB/SndB first (parallel), then ErrF/SndF (parallel).")
