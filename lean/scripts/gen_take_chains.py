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

for (fam, final_name, def_name, list_name, P, total, c, tag) in SPLITS:
    starts = list(range(0, total, c))
    per = (len(starts) + NSEG - 1) // NSEG
    segs = [starts[k*per:(k+1)*per] for k in range(NSEG)]
    tmods = []
    for k in range(NSEG):
        seg = sorted(segs[k])
        a_hi = seg[-1] + min(c, total - seg[-1])   # the segment's exclusive top
        mod = f"B5QFix{fam}T{k}"
        tmods.append(mod)
        with open(os.path.join(outdir, mod + ".lean"), "w", encoding="utf-8", newline="\n") as f:
            f.write(HDR)
            for cf in CHUNK_IMPORTS[fam]:
                f.write(f"import LeanReceipts.{cf}\n")
            f.write(f"\n-- {mod}: the SELF-CONTAINED take-form thread over [a in [{seg[0]}, {a_hi})),\n")
            f.write("-- no cross-segment imports (the olean-load chain is dead).\n\n")
            f.write("namespace B5Q\n\nopen B5F B5J B5L Step\n\n")
            f.write("set_option maxHeartbeats 1000000000\nset_option maxRecDepth 5000000\n\n")
            # the base: the empty take at the segment top
            f.write(f"theorem {tag}t{k}_base : (({list_name}.drop {a_hi}).take 0).all {P} = true := rfl\n\n")
            prev = f"{tag}t{k}_base"
            for a in reversed(seg):
                ci = min(c, total - a)
                f.write(f"theorem {tag}t{k}_{a} : (({list_name}.drop {a}).take ({a_hi} - {a})).all {P} = true := by\n"
                        f"  exact take_thread_step {P} {list_name} {a} {ci} ({a_hi} - {a} - {ci}) {tag}_chunk_{a} {prev}\n\n")
                prev = f"{tag}t{k}_{a}"
            f.write("end B5Q\n")
        print(mod, "written,", len(seg), "take-threads")

    # ---- the FINAL file (the family module): the flat 24-way composition ----
    mod_f = f"B5QFix{fam}"
    with open(os.path.join(outdir, mod_f + ".lean"), "w", encoding="utf-8", newline="\n") as f:
        f.write(HDR)
        for tm in tmods:
            f.write(f"import LeanReceipts.{tm}\n")
        f.write(f"\n-- {mod_f}: the flat composition of the 24 take-products\n")
        f.write("-- (24 theorems, the quadratic law bounded).\n\n")
        f.write("namespace B5Q\n\nopen B5F B5J B5L Step\n\n")
        f.write("set_option maxHeartbeats 1000000000\nset_option maxRecDepth 5000000\n\n")
        # the vacuous tail: (drop total).all P = true
        f.write(f"theorem {tag}vac : (({list_name}.drop {total}).all {P}) = true := rfl\n\n")
        prev = f"{tag}vac"
        # the segment tops, ascending
        tops = [sorted(segs[k])[-1] + min(c, total - sorted(segs[k])[-1]) for k in range(NSEG)]
        for k in reversed(range(NSEG)):
            seg = sorted(segs[k])
            a_lo = seg[0]
            a_hi = tops[k]
            f.write(f"theorem {tag}s_{k} : (({list_name}.drop {a_lo}).all {P}) = true := by\n"
                    f"  exact take_append_all_split {P} {list_name} {a_lo} {a_hi - a_lo} {tag}t{k}_{a_lo} {prev}\n\n")
            prev = f"{tag}s_{k}"
        f.write(f"theorem {final_name} : {def_name} = true := {tag}s_0\n\n")
        f.write("end B5Q\n")
    print(mod_f, "final written (the flat 24-way composition + the final theorem)")

print("\nTHE TAKE-FORM RESTRUCTURE EMITTED - 48 independent segments + 2 flat finals.")
