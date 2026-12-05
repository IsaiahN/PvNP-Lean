import os, sys
sys.stdout.reconfigure(encoding="utf-8")
outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"

Pe_err = "(fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)"
Pe_snd = ("(fun pr => (List.range 5).all (fun k => "
          "evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))")

HDR = ("import LeanReceipts.B5QDataDefsAll\n"
       "import LeanReceipts.ProbeMach\n"
       "import LeanReceipts.B5QInsts\n\n")

CHUNK_IMPORTS = {"F6s3Err": [f"B5QFixF6s3ErrC{i}" for i in range(6)],
                 "F6s3Snd": [f"B5QFixF6s3SndC{i}" for i in range(6)]}

SPLITS = [
    ("F6s3Err", "F6s3_err_true", "F6s3_err", "Fpairs6s3", Pe_err, 46792, 200, "v4e3"),
    ("F6s3Snd", "F6s3_sound_true", "F6s3_sound", "Fpairs6s3", Pe_snd, 46792, 200, "v4s3"),
]
NSEG = 24

for (fam, final_name, def_name, list_name, P, total, c, tag) in SPLITS:
    starts = list(range(0, total, c))          # 234 chunk starts
    segs = [starts[i::NSEG] for i in range(NSEG)]   # NO - sequential contiguous split below
    # contiguous contiguous quarters:
    per = len(starts) // NSEG
    segs = [starts[k*per:(k+1)*per] for k in range(NSEG)]
    # Q3 = the tail segment (the HIGHEST a values), Q0 = the head (a from 0)
    for k in range(NSEG):
        seg = sorted(segs[k])                  # ascending a
        if k == NSEG - 1:
            mod = f"B5QFix{fam}Q{k}"           # the tail
        elif k == 0:
            mod = f"B5QFix{fam}"               # the head keeps the family module name
        else:
            mod = f"B5QFix{fam}Q{k}"
        with open(os.path.join(outdir, mod + ".lean"), "w", encoding="utf-8", newline="\n") as f:
            f.write(HDR)
            for cf in CHUNK_IMPORTS[fam]:
                f.write(f"import LeanReceipts.{cf}\n")
            if k < NSEG - 1:
                f.write(f"import LeanReceipts.B5QFix{fam}Q{k+1}\n")
            f.write(f"\n-- {mod}: the quarter-{k} thread ({len(seg)} chunks, a in [{seg[0]}, {seg[-1]+c})).\n\n")
            f.write("namespace B5Q\n\nopen B5F B5J B5L Step\n\n")
            f.write("set_option maxHeartbeats 1000000000\nset_option maxRecDepth 5000000\n\n")
            prev = None
            for a in reversed(seg):
                ci = min(c, total - a)
                if prev is None:
                    if k == NSEG - 1:
                        # the tail quarter's last thread: the direct decide
                        f.write(f"theorem {tag}q{k}_chain_{a} : (({list_name}.drop {a}).all {P}) = true := by decide\n\n")
                    else:
                        # the join: the next quarter's bottom theorem
                        f.write(f"theorem {tag}q{k}_chain_{a} : (({list_name}.drop {a}).all {P}) = true := by\n"
                                f"  exact take_append_all_split {P} {list_name} {a} {ci} {tag}_chunk_{a} {tag}q{k+1}_chain_{a+ci}\n\n")
                else:
                    f.write(f"theorem {tag}q{k}_chain_{a} : (({list_name}.drop {a}).all {P}) = true := by\n"
                            f"  exact take_append_all_split {P} {list_name} {a} {ci} {tag}_chunk_{a} {prev}\n\n")
                prev = f"{tag}q{k}_chain_{a}"
            if k == 0:
                f.write(f"theorem {final_name} : {def_name} = true := {tag}q0_chain_0\n\n")
            f.write("end B5Q\n")
        print(mod, "written,", len(seg), "threads")

print("\nTHE QUARTERS EMITTED - Q3 (tail) first, then Q2, Q1, Q0.")
