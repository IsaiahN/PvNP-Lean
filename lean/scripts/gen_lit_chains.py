import os, sys
sys.stdout.reconfigure(encoding="utf-8")
outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"

Pe_err = "(fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)"
Pe_snd = ("(fun pr => (List.range 5).all (fun k => "
          "evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))")

HDR = ("import LeanReceipts.B5QDataDefsAll\n"
       "import LeanReceipts.ProbeMach\n"
       "import LeanReceipts.B5QInsts\n"
       "import LeanReceipts.B5QTakeSplit\n\n")

CHUNK_IMPORTS = {"F6s3Err": [f"B5QFixF6s3ErrC{i}" for i in range(6)],
                 "F6s3Snd": [f"B5QFixF6s3SndC{i}" for i in range(6)]}

SPLITS = [
    ("F6s3Err", "F6s3_err_true", "F6s3_err", "Fpairs6s3", Pe_err, 46792, 200, "v4e3"),
    ("F6s3Snd", "F6s3_sound_true", "F6s3_sound", "Fpairs6s3", Pe_snd, 46792, 200, "v4s3"),
]
NSEG = 24

# THE LITERAL-COUNT VARIANT: every take-count is a computed literal -
# NO subtraction terms anywhere (the subtraction-defeq loop is the suspect).
for (fam, final_name, def_name, list_name, P, total, c, tag) in SPLITS:
    starts = list(range(0, total, c))
    per = (len(starts) + NSEG - 1) // NSEG
    segs = [starts[k*per:(k+1)*per] for k in range(NSEG)]
    tmods = []
    for k in range(NSEG):
        seg = sorted(segs[k])
        a_hi = seg[-1] + min(c, total - seg[-1])
        mod = f"B5QFix{fam}BL{k}"
        tmods.append(mod)
        with open(os.path.join(outdir, mod + ".lean"), "w", encoding="utf-8", newline="\n") as f:
            f.write(HDR)
            for cf in CHUNK_IMPORTS[fam]:
                f.write(f"import LeanReceipts.{cf}\n")
            f.write(f"\n-- {mod}: the take-form thread with LITERAL counts (no subtractions).\n\n")
            f.write("namespace B5Q\n\nopen B5F B5J B5L Step\n\n")
            f.write("set_option maxHeartbeats 1000000000\nset_option maxRecDepth 5000000\n\n")
            f.write(f"theorem {tag}bl{k}_base : (({list_name}.drop {a_hi}).take 0).all {P} = true := rfl\n\n")
            prev = f"{tag}bl{k}_base"
            for a in reversed(seg):
                ci = min(c, total - a)
                width = a_hi - a            # computed LITERAL
                d = width - ci              # computed LITERAL
                f.write(f"theorem {tag}bl{k}_{a} : (({list_name}.drop {a}).take {width}).all {P} = true := by\n"
                        f"  exact take_thread_step {P} {list_name} {a} {ci} {d} {tag}_chunk_{a} {prev}\n\n")
                prev = f"{tag}bl{k}_{a}"
            f.write("end B5Q\n")
        tmods.append(mod)

    # the final: the flat composition with literal widths
    mod_f = f"B5QFix{fam}LF"
    with open(os.path.join(outdir, mod_f + ".lean"), "w", encoding="utf-8", newline="\n") as f:
        f.write(HDR)
        for tm in tmods:
            f.write(f"import LeanReceipts.{tm}\n")
        f.write(f"\n-- {mod_f}: the flat composition (the literal-count segment products).\n\n")
        f.write("namespace B5Q\n\nopen B5F B5J B5L Step\n\n")
        f.write("set_option maxHeartbeats 1000000000\nset_option maxRecDepth 5000000\n\n")
        f.write(f"theorem {tag}lfvac : (({list_name}.drop {total}).all {P}) = true := rfl\n\n")
        prev = f"{tag}lfvac"
        tops = [sorted(segs[k])[-1] + min(c, total - sorted(segs[k])[-1]) for k in range(NSEG)]
        for k in reversed(range(NSEG)):
            seg = sorted(segs[k])
            a_lo = seg[0]
            a_hi = tops[k]
            width = a_hi - a_lo     # literal
            f.write(f"theorem {tag}lf_{k} : (({list_name}.drop {a_lo}).all {P}) = true := by\n"
                    f"  exact take_append_all_split {P} {list_name} {a_lo} {width} {tag}bl{k}_{a_lo} {prev}\n\n")
            prev = f"{tag}lf_{k}"
        f.write(f"theorem {final_name} : {def_name} = true := {tag}lf_0\n\n")
        f.write("end B5Q\n")
    print(mod_f, "LF final written")

print("\nTHE LITERAL-COUNT VARIANT EMITTED.")
