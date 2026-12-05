import re, os

src = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5qData.lean"
outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"
text = open(src, encoding="utf-8").read()
lines = text.split("\n")

# ---------- 1. SPLIT into declaration blocks (docstrings attach to the next decl) ----------
blocks = []          # each: (kind, name, lines-list)
cur = []             # pending docstring/comment lines
cur_doc = False
i = 0
while i < len(lines):
    ln = lines[i]
    if re.match(r"^/-", ln):                     # a docstring start
        cur = [ln]; cur_doc = True; i += 1; continue
    m = re.match(r"^(theorem|def|example) (\w+)", ln)
    if m:
        kind, name = m.group(1), m.group(2)
        blk = [ln]; i += 1
        depth = ln.count("(") - ln.count(")")
        # accumulate until the declaration ends: a top-level blank line followed by
        # another decl marker, or the file end. Heuristic: the decl ends at a line
        # that is empty AND the next non-empty line starts a new decl/-/blank run.
        while i < len(lines):
            nxt = lines[i]
            if nxt.strip() == "" :
                # look ahead: if the next non-empty line starts a decl, end here
                k = i
                while k < len(lines) and lines[k].strip() == "": k += 1
                if k >= len(lines) or re.match(r"^(theorem|def|example|/-)", lines[k]):
                    break
                blk.append(nxt); i += 1; continue
            if re.match(r"^(theorem|def|example) \w", nxt) or re.match(r"^/-", nxt):
                break
            blk.append(nxt); i += 1
        # trim trailing empties into the gap
        while blk and blk[-1].strip() == "": blk.pop()
        if cur_doc and cur:
            blk = cur + [""] + blk
        blocks.append((kind, name, blk, 0))
        cur = []; cur_doc = False
        continue
    # a stray line (the namespace/open/ends) - attach to the current run
    cur.append(ln); i += 1
# the trailing lines (end B5Q etc.)
if cur:
    blocks.append(("tail", "", cur, 0))

print("blocks:", len(blocks))
for k, n, b, _f in blocks[:8]:
    print("  ", k, n, len(b))

# ---------- 2. CLASSIFY ----------
HEAVY = {"restSigOk6s2_true", "F6s2_err_true", "F6s2_sound_true",
         "resist6s2_l2_true", "F6s3_err_true", "F6s3_sound_true", "F6s3_valid"}
# resist8s2_l1_true / resist8s3_l1_true: the dead session's chunked fix - keep together

def block_text(b): return "\n".join(b)
FAM_SUPPLIED = HEAVY | {"headSigOk6_true", "F6s2_len", "F6s2_nodup", "F6s2_valid",
                        "resist6s2_l1_true", "F6s2idx", "restIdx6s2", "restSig6s2",
                        "headSig6", "headData6", "restData6s2", "cert6s2", "certLab6",
                        "p6", "censusClass6", "censusClass8", "cert8s2", "cert8s3",
                        "certLab8s2", "certLab8s3", "p8", "syntDom6", "syntMatch6",
                        "syntDom8", "syntMatch8", "c0gate6", "c0gate8"}
def block_refs_heavy(b):
    t = block_text(b)
    return any(re.search(r"\b" + re.escape(h) + r"\b", t) for h in FAM_SUPPLIED)

defs_blocks, umbrella_blocks, families = [], [], []
# the family assignment: (the heavy name -> the family file)
FAM_OF = {"restSigOk6s2_true": "B5QFixRestSig", "F6s2_err_true": "B5QFixF6s2Err",
          "F6s2_sound_true": "B5QFixF6s2Snd", "resist6s2_l2_true": "B5QFixRestSig",
          "F6s3_err_true": "B5QFixF6s3Err", "F6s3_sound_true": "B5QFixF6s3Snd",
          "F6s3_valid": "B5QFixF6s3Val"}

for kind, name, blk, _f in blocks:
    if name in HEAVY:
        families.append((FAM_OF[name], name, blk)); continue
    if kind == "tail":
        umbrella_blocks.append((kind, name, blk, 0)); continue
    if block_refs_heavy(blk) and kind == "theorem":
        umbrella_blocks.append((kind, name, blk, 0)); continue
    defs_blocks.append((kind, name, blk, 0))

print("defs blocks:", len(defs_blocks), " umbrella blocks:", len(umbrella_blocks),
      " family heavy blocks:", len(families))

# ---------- 3. EMIT ----------
HDR = ("import LeanReceipts.Block5qBase\nimport LeanReceipts.ProbeMach\n\n"
       "namespace B5Q\n\nopen B5F B5J B5L Step\n\n"
       "set_option maxHeartbeats 100000000\nset_option maxRecDepth 100000\n\n")

# 3a. the defs file: everything non-heavy, non-consumer
with open(os.path.join(outdir, "B5QDataDefs.lean"), "w", encoding="utf-8") as f:
    f.write("import LeanReceipts.Block5qBase\nimport LeanReceipts.ProbeMach\n\n"
            "/-- B5QDataDefs: the data definitions + the light theorems (the heavy\n"
            "by-decides live in the family files; the consumers in B5QFix). -/\n"
            "namespace B5Q\n\nopen B5F B5J B5L Step\n\n")
    for kind, name, blk, _f in defs_blocks:
        f.write(block_text(blk) + "\n\n")
    # the resist8 chunked fix + the l2 exhibit live here if present in the blocks
    f.write("\nend B5Q\n")
print("B5QDataDefs written")

# 3b. the family files: the heavy theorems REPLACED by the getD-interval chains
# (the chunk decides + the getD_forall_split chains + all_from_getD_forall)
# the getD-form predicates (from the v4 plans)
Pe_rest = ("(fun j => let idx := restIdx6s2.getD j (0, 0); let sg := restSig6s2.getD j []; "
           "(sg.getD 0 false == evalRich (restOf6s2 idx) (cert6s2.getD 0 [])) && "
           "((sg.getD 1 false == evalRich (restOf6s2 idx) (cert6s2.getD 1 [])) && "
           "((sg.getD 2 false == evalRich (restOf6s2 idx) (cert6s2.getD 2 [])) && "
           "((sg.getD 3 false == evalRich (restOf6s2 idx) (cert6s2.getD 3 [])) && "
           "((sg.getD 4 false == evalRich (restOf6s2 idx) (cert6s2.getD 4 [])) && "
           "(sg.getD 5 false == evalRich (restOf6s2 idx) p6))))))")
Pe_err = ("(fun j => let e := F6s2idx.getD j (0, 0); "
          "evalRich (pairCirc (atG censusClass6 e.1) (restOf6s2 (atP restIdx6s2 e.2))) p6 == true)")
Pe_snd = ("(fun j => let e := F6s2idx.getD j (0, 0); (List.range 5).all (fun k => "
          "evalRich (pairCirc (atG censusClass6 e.1) (restOf6s2 (atP restIdx6s2 e.2))) (cert6s2.getD k []) == atB certLab6 k))")
Pe63_err = ("(fun j => let e := F6s3idx.getD j (0, 0, 0, 0); "
            "evalRich (pairCirc (Fhead6s3 e) (Frest6s3 e)) p6 == true)")
Pe63_snd = ("(fun j => let e := F6s3idx.getD j (0, 0, 0, 0); (List.range 5).all (fun k => "
            "evalRich (pairCirc (Fhead6s3 e) (Frest6s3 e)) (cert6s2.getD k []) == atB certLab6 k))")
P63_val = ("(fun j => let e := F6s3idx.getD j (0, 0, 0, 0); "
           "e.1 < censusClass6.length && e.2.1 < censusClass6.length && "
           "e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)")

def emit_chain(f, final_name, list_name, P, total, c, tag):
    f.write(f"\n/-- THE GETD-INTERVAL CHAIN FOR {final_name} ({total} elements, intervals of {c}). -/\n")
    starts = list(range(0, total, c))
    f.write(f"\ntheorem {tag}_base : (List.range 0).all (fun t => {P} t) = true := rfl\n")
    prev = f"{tag}_base"
    for a in reversed(starts):
        ci = min(c, total - a)
        thm = f"{tag}_chunk_{a}"
        f.write(f"\ntheorem {thm} : (List.range {ci}).all (fun t => {P} ({a} + t)) = true := by decide\n")
        f.write(f"\ntheorem {tag}_step_{a} : forall j : Nat, {a} <= j -> j < {a + ci} -> {P} j = true := by\n"
                f"  exact forall_of_range_chunk {P} default {list_name} {a} {ci} {thm}\n")
        f.write(f"\ntheorem {tag}_chain_{a} : forall j : Nat, j < {total} -> {P} j = true := by\n"
                f"  exact getD_forall_split {P} default {list_name} {total} {a} {ci} (by omega) {tag}_step_{a} {prev}\n")
        prev = f"{tag}_chain_{a}"
    f.write(f"\ntheorem {final_name} : {def_name} = true := by\n"
            f"  exact all_from_getD_forall {P} default {list_name} {prev}\n")

FAM_SPECS = {
    "B5QFixRestSig": [("restSigOk6s2_true", "restSigOk6s2", "restIdx6s2", Pe_rest, 6747, 250, "v4rs")],
    "B5QFixF6s2Err": [("F6s2_err_true", "F6s2_err", "F6s2idx", Pe_err, 2716, 200, "v4e2")],
    "B5QFixF6s2Snd": [("F6s2_sound_true", "F6s2_sound", "F6s2idx", Pe_snd, 2716, 200, "v4s2")],
    "B5QFixF6s3Err": [("F6s3_err_true", "F6s3_err", "F6s3idx", Pe63_err, 46792, 200, "v4e3")],
    "B5QFixF6s3Snd": [("F6s3_sound_true", "F6s3_sound", "F6s3idx", Pe63_snd, 46792, 200, "v4s3")],
    "B5QFixF6s3Val": [("F6s3_valid", "F6s3_valid", "F6s3idx", P63_val, 46792, 500, "v4v3")],
}
FAM_IMPORTS = {
    "B5QFixRestSig": "import LeanReceipts.Block5qDataDefs",
    "B5QFixF6s2Err": "import LeanReceipts.Block5qDataDefs",
    "B5QFixF6s2Snd": "import LeanReceipts.Block5qDataDefs",
    "B5QFixF6s3Err": "import LeanReceipts.Block5qDataDefs",
    "B5QFixF6s3Snd": "import LeanReceipts.Block5qDataDefs",
    "B5QFixF6s3Val": "import LeanReceipts.Block5qDataDefs",
}

for fam, specs in FAM_SPECS.items():
    path = os.path.join(outdir, fam + ".lean")
    with open(path, "w", encoding="utf-8") as f:
        f.write(f"/-- {fam}: the getD-interval chain family (the bounded chunk decides). -/\n")
        f.write("import LeanReceipts.Block5qBase\nimport LeanReceipts.ProbeMach\n")
        f.write(FAM_IMPORTS[fam] + "\n\nnamespace B5Q\n\nopen B5F B5J B5L Step\n\n")
        f.write("set_option maxHeartbeats 100000000\nset_option maxRecDepth 100000\n\n")
        for (final_name, def_name, list_name, P, total, c, tag) in specs:
            emit_chain(f, final_name, list_name, P, total, c, tag)
        # the l2 exhibit lives in the RestSig family (restData6s2 in scope? restData6s2 is in the DEFS file)
        if fam == "B5QFixRestSig":
            f.write("""
/-- THE L2 FALSIFIER-AS-THEOREM: the VM diagnostic found 22 cert-correct
2-gate rest reps; the exhibit is the rep at position 577. -/

def l2Ex6s2 : (Nat \u00d7 Nat) \u00d7 List Bool := (restIdx6s2.getD 577 (0, 0), restSig6s2.getD 577 [])

theorem l2Ex6s2_correct : (List.range 5).all (fun k =>
    evalRich (restOf6s2 l2Ex6s2.1) (cert6s2.getD k []) == atB certLab6 k) = true := by
  decide

theorem resist6s2_l2_exhibited : \u2203 e \u2208 restData6s2,
    (List.range 5).all (fun k =>
      evalRich (restOf6s2 e.1) (cert6s2.getD k []) == atB certLab6 k) := by
  refine \u27e8l2Ex6s2, ?_, l2Ex6s2_correct\u27e9
  rw [restData6s2, zipW]
  exact List.getElem_zipW_left  -- fallback: iterate if the name differs
""")
    print(fam, "written")

# 3c. the umbrella: the consumers + the family imports
with open(os.path.join(outdir, "B5QFix.lean"), "w", encoding="utf-8") as f:
    f.write("/-- B5QFix: the umbrella - the family imports + the consumers. -/\n")
    f.write("import LeanReceipts.B5QDataDefsAll\n")
    for fam in FAM_SPECS:
        f.write(f"import LeanReceipts.{fam}\n")
    f.write("\nnamespace B5Q\n\nopen B5F B5J B5L Step\n\n")
    for kind, name, blk, _f in umbrella_blocks:
        f.write(block_text(blk) + "\n\n")
    f.write("\nend B5Q\n")
print("B5QFix written")
