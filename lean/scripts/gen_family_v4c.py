import os

outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"

# ============================================================
# v4c: THE FLAT DEPENDENCY DESIGN.
# The chunk decides are MUTUALLY INDEPENDENT - only the chain
# theorems thread them. So: one chunk-group file per ~40 chunk
# decides (no sibling imports - all compile in parallel waves),
# then ONE light chain file per family (forall_trans threading),
# then the umbrella.
# The data-list getD form (each def's OWN lambda + OWN list).
# ============================================================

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
    "RestSig": [("restSigOk6s2_true", "restSigOk6s2", "restData6s2", Pe_rest, 6747, 250, "v4rs", True)],
    "F6s2Err": [("F6s2_err_true", "F6s2_err", "Fpairs6s2", Pe_err, 2716, 200, "v4e2", True)],
    "F6s2Snd": [("F6s2_sound_true", "F6s2_sound", "Fpairs6s2", Pe_snd, 2716, 200, "v4s2", True)],
    "F6s3Err": [("F6s3_err_true", "F6s3_err", "Fpairs6s3", Pe_err, 46792, 200, "v4e3", True)],
    "F6s3Snd": [("F6s3_sound_true", "F6s3_sound", "Fpairs6s3", Pe_snd, 46792, 200, "v4s3", True)],
    "F6s3Val": [("F6s3_valid", None, "F6s3idx", P63_val, 46792, 500, "v4v3", True)],
}

PER_FILE = 40   # the proven elaborator-arena bound (~30-50 decides/file)

HDR = ("import LeanReceipts.B5QDataDefsAll\n"
       "import LeanReceipts.ProbeMach\n\n")

# the Inhabited instances (the default element for the getD fallback):
# MidRich's invariant tt.length = 2 ^ wires.length forces tt = [false] for
# wires = []; Ac0Rich.mk [] is the empty OR.
INST = ("-- the Inhabited instances (the getD fallback element)\n"
        "instance : Inhabited MidRich := \u27e8[], [false], by simp, by simp\u27e9\n"
        "instance : Inhabited Ac0Rich := \u27e8Ac0Rich.mk []\u27e9\n\n")

manifest = {}   # fam -> dict(chunk_files=[names], final_subfile=...)
chunk_file_list = []   # (modname, fam) in emission order

for fam, specs in FAM_SPECS.items():
    (final_name, def_name, list_name, P, total, c, tag, dropform) = specs[0]
    starts = list(range(0, total, c))
    groups = [starts[i:i+PER_FILE] for i in range(0, len(starts), PER_FILE)]
    cfiles = []
    for gi, grp in enumerate(groups):
        mod = f"B5QFix{fam}C{gi}"
        with open(os.path.join(outdir, mod + ".lean"), "w", encoding="utf-8", newline="\n") as f:
            f.write(HDR)
            f.write(f"-- {mod}: the chunk decides for {final_name}, group {gi}.\n\n")
            f.write("namespace B5Q\n\nopen B5F B5J B5L Step\n\n")
            f.write(INST)
            f.write("set_option maxHeartbeats 100000000\nset_option maxRecDepth 100000\n\n")
            if dropform:
                for a in grp:
                    ci = min(c, total - a)
                    f.write(f"theorem {tag}_chunk_{a} : (({list_name}.drop {a}).take {ci}).all {P} = true := by decide\n\n")
            else:
                for a in grp:
                    ci = min(c, total - a)
                    end = a + ci
                    f.write(f"theorem {tag}_chunk_{a} : (List.range {ci}).all (fun t => {P} ({list_name}.getD ({a} + t) default)) = true := by decide\n\n")
                    f.write(f"theorem {tag}_step_{a} : forall j : Nat, {a} <= j -> j < {end} -> {P} ({list_name}.getD j default) = true := by\n"
                            f"  exact forall_of_range_chunk {P} default {list_name} {a} {ci} {tag}_chunk_{a}\n\n")
            f.write("end B5Q\n")
        cfiles.append(mod)
        chunk_file_list.append((mod, fam))
    manifest[fam] = dict(cfiles=cfiles, final=final_name, defn=def_name,
                         list=list_name, P=P, total=total, c=c, tag=tag)
    print(fam, "->", len(cfiles), "chunk files")

# ---- the chain files ----
L2_EXHIBIT = """
/-- THE L2 FALSIFIER-AS-THEOREM: the VM diagnostic found 22 cert-correct
2-gate rest reps; the exhibit is the rep at position 577. -/

def l2Ex6s2 : (Nat \u00d7 Nat) \u00d7 List Bool := (restIdx6s2.getD 577 (0, 0), restSig6s2.getD 577 [])

theorem l2Ex6s2_correct : (List.range 5).all (fun k =>
    evalRich (restOf6s2 l2Ex6s2.1) (cert6s2.getD k []) == atB certLab6 k) = true := by
  decide
"""

for fam, m in manifest.items():
    mod = f"B5QFix{fam}"
    with open(os.path.join(outdir, mod + ".lean"), "w", encoding="utf-8", newline="\n") as f:
        f.write(HDR)
        for cf in m["cfiles"]:
            f.write(f"import LeanReceipts.{cf}\n")
        f.write(f"\n-- {mod}: the forall_trans chain over the chunk groups (light:\n"
                "-- every chunk decide is supplied by the imported group files).\n\n")
        f.write("namespace B5Q\n\nopen B5F B5J B5L Step\n\n")
        f.write(INST)
        f.write("set_option maxHeartbeats 100000000\nset_option maxRecDepth 100000\n\n")
        tag, list_name, P, total, c = m["tag"], m["list"], m["P"], m["total"], m["c"]
        starts = list(range(0, total, c))
        if dropform:
            # the backward chain over drops: the last chunk's remnant IS its
            # elements; take_append_all_split composes one step back at a time.
            prev = None
            for a in reversed(starts):
                ci = min(c, total - a)
                if prev is None:
                    f.write(f"theorem {tag}_chain_{a} : (({list_name}.drop {a}).all {P}) = true := by decide\n\n")
                else:
                    f.write(f"theorem {tag}_chain_{a} : (({list_name}.drop {a}).all {P}) = true := by\n"
                            f"  exact take_append_all_split {P} {list_name} {a} {ci} {tag}_chunk_{a} {prev}\n\n")
                prev = f"{tag}_chain_{a}"
        else:
            f.write(f"theorem {tag}_base : forall j : Nat, j < 0 -> {P} ({list_name}.getD j default) = true :=\n"
                    f"  fun j hj => absurd hj (Nat.not_lt_zero j)\n\n")
            prev = f"{tag}_base"
            for a in starts:
                ci = min(c, total - a)
                end = a + ci
                f.write(f"theorem {tag}_chain_{a} : forall j : Nat, j < {end} -> {P} ({list_name}.getD j default) = true := by\n"
                        f"  exact forall_trans {P} default {list_name} {a} {end} (Nat.le_add_right {a} {ci}) {prev} {tag}_step_{a}\n\n")
                prev = f"{tag}_chain_{a}"
        if dropform:
            f.write(f"theorem {m['final']} : ({list_name}.all {P}) = true := {tag}_chain_0\n")
        elif m["defn"] is not None:
            f.write(f"theorem {m['final']} : {m['defn']} = true := by\n"
                    f"  unfold {m['defn']}\n"
                    f"  exact all_from_getD_forall {P} default {list_name} {prev}\n")
        else:
            f.write(f"theorem {m['final']} : ({list_name}.all {P}) = true := by\n"
                    f"  exact all_from_getD_forall {P} default {list_name} {prev}\n")
        if fam == "RestSig":
            f.write(L2_EXHIBIT)
        f.write("\nend B5Q\n")
    print(mod, "chain file written")

# ---- the umbrella ----
with open(os.path.join(outdir, "B5QFix.lean"), "w", encoding="utf-8", newline="\n") as f:
    f.write(HDR)
    for fam in FAM_SPECS:
        f.write(f"import LeanReceipts.B5QFix{fam}\n")
    f.write("\n-- B5QFix: the umbrella - the family chain files.\n\n")
    f.write("namespace B5Q\n\nopen B5F B5J B5L Step\n\n")
    f.write(INST)
    f.write("\nend B5Q\n")
print("B5QFix umbrella written")

# ---- the wave plan: 3 concurrent shells, files round-robin ----
waves = [[], [], []]
for i, (mod, fam) in enumerate(chunk_file_list):
    waves[i % 3].append(mod)
for wi, w in enumerate(waves):
    print(f"WAVE-{wi}: " + " ".join(w))
