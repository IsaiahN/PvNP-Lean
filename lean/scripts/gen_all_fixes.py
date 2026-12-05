import re, os

outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"

# ============================================================
# PART 1: THE INLINE-LETS FIX FOR ALL 6 FAMILY FILES
# The Pe_* predicates have `let idx := ...; let sg := ...` bindings that
# create a type gap with getD_forall_split's `P : α → Bool` signature.
# The fix: inline the lets into the body (direct getD expressions).
# ============================================================

def inline_lets(pred_text):
    """Replace `let x := expr; body` with the body where x is substituted by expr."""
    # the pattern: let NAME := EXPR; BODY -> substitute NAME in BODY
    # for the Pe predicates, the lets are:
    #   let idx := restIdx6s2.getD j (0, 0)
    #   let sg := restSig6s2.getD j []
    # the body references: idx -> the getD, sg -> the getD
    t = pred_text
    t = t.replace("let idx := restIdx6s2.getD j (0, 0); ", "")
    t = t.replace("let sg := restSig6s2.getD j []; ", "")
    t = t.replace("restOf6s2 idx", "restOf6s2 (restIdx6s2.getD j (0, 0))")
    t = t.replace("sg.getD 0 false", "(restSig6s2.getD j []).getD 0 false")
    t = t.replace("sg.getD 1 false", "(restSig6s2.getD j []).getD 1 false")
    t = t.replace("sg.getD 2 false", "(restSig6s2.getD j []).getD 2 false")
    t = t.replace("sg.getD 3 false", "(restSig6s2.getD j []).getD 3 false")
    t = t.replace("sg.getD 4 false", "(restSig6s2.getD j []).getD 4 false")
    t = t.replace("sg.getD 5 false", "(restSig6s2.getD j []).getD 5 false")
    return t

families = ["B5QFixRestSig.lean", "B5QFixF6s2Err.lean", "B5QFixF6s2Snd.lean",
            "B5QFixF6s3Err.lean", "B5QFixF6s3Snd.lean", "B5QFixF6s3Val.lean"]

for fn in families:
    path = os.path.join(outdir, fn)
    t = open(path, encoding="utf-8").read()
    fixed = inline_lets(t)
    if fixed != t:
        open(path, "w", encoding="utf-8").write(fixed)
        print(fn, ": lets inlined")
    else:
        print(fn, ": no lets found (check the predicate form)")

# ============================================================
# PART 2: THE S-FAMILY SURGERY GENERATORS (all 7 files)
# Each s* file: the duplicate decides removed, the fundist/complete
# rewritten in range+getD form, the outer loops chunked with the
# getD_forall_split machinery.
# ============================================================

S_FILES = {
    "ProbeQ_s2.lean": "ProbeQ_s2_fixed.lean",
    "ProbeQ_s3.lean": "ProbeQ_s3_fixed.lean",
    "ProbeQ_s4.lean": "ProbeQ_s4_fixed.lean",
    "ProbeQ_sa.lean": "ProbeQ_sa_fixed.lean",
    "ProbeQ_sb.lean": "ProbeQ_sb_fixed.lean",
    "ProbeQ_sc.lean": "ProbeQ_sc_fixed.lean",
    "ProbeQ_sd.lean": "ProbeQ_sd_fixed.lean",
}

DUPS_COMMON = ["restSigOk6s2_true", "headSigOk6_true", "F6s2_len", "F6s2_nodup",
               "F6s2_valid", "F6s2_err_true", "F6s2_sound_true", "resist6s2_l1_true"]
# the additional duplicates per file (the F6s3/F8s3 families in s3/s4/sd)
DUPS_EXTRA = {
    "ProbeQ_s3.lean": ["F6s3_err_true", "F6s3_sound_true", "F6s3_valid", "F6s3_len"],
    "ProbeQ_s4.lean": ["F8s3_err_true", "F8s3_sound_true", "F8s3_len", "F8s3_valid", "F8s2_len"],
    "ProbeQ_sd.lean": ["F6s3_err_true", "F6s3_sound_true", "F6s3_len"],
}

MACH_IMPORT = """
/- THE S-FAMILY MACHINERY (the proven bridges from ProbeMach). -/

theorem sfx_all_append_true' {A : Type} (P : A -> Bool) (l1 l2 : List A) :
    (l1 ++ l2).all P = (l1.all P && l2.all P) := by
  induction l1 with
  | nil => simp
  | cons a t ih => simp [List.all_cons, ih, Bool.and_assoc]

theorem sfx_take_append_all_split {A : Type} (P : A -> Bool) (l : List A) (a c : Nat)
    (h1 : ((l.drop a).take c).all P = true)
    (h2 : ((l.drop (a + c)).all P) = true) :
    ((l.drop a).all P) = true := by
  have hd : l.drop a = (l.drop a).take c ++ l.drop (a + c) := by
    rw [<- List.drop_drop, List.take_append_drop c (l.drop a)]
  rw [hd, sfx_all_append_true' P, h1, h2]; rfl

theorem sfx_all_from_getD_forall {A : Type} (P : A -> Bool) (d : A) (l : List A) :
    (forall i : Nat, i < l.length -> P (l.getD i d) = true) -> l.all P = true := by
  intro hall
  rw [List.all_eq_true]
  intro x hx
  obtain EXISTSi, hi, hget := exists_getD_of_mem d l x hx
  rw [<- hget]
  exact hall i hi

theorem sfx_forall_of_range_chunk {A : Type} (P : A -> Bool) (d : A) (l : List A) (a c : Nat)
    (h : (List.range c).all (fun t => P (l.getD (a + t) d)) = true) :
    forall j : Nat, a <= j -> j < a + c -> P (l.getD j d) = true := by
  intro j hja hjc
  have hm : (j - a) IN List.range c := List.mem_range.mpr (show j - a < c by omega)
  have hall := List.all_eq_true.mp h (j - a) hm
  have hidx : a + (j - a) = j := by omega
  rw [hidx] at hall
  exact hall

theorem sfx_getD_forall_split {A : Type} (P : A -> Bool) (d : A) (l : List A) (n a c : Nat)
    (hac : a + c <= n)
    (h1 : forall j : Nat, j < a + c -> P (l.getD j d) = true)
    (h2 : forall j : Nat, a + c <= j -> j < n -> P (l.getD j d) = true) :
    forall j : Nat, j < n -> P (l.getD j d) = true := by
  intro j hj
  rcases Nat.lt_or_ge j (a + c) with hlt | hge
  - exact h1 j hlt
  - exact h2 j hge hj
""".replace("IN", "\u2208").replace("EXISTS", "\u2203")

for src_name, dst_name in S_FILES.items():
    src_path = os.path.join(outdir, src_name)
    if not os.path.exists(src_path):
        print(src_name, ": MISSING"); continue
    t = open(src_path, encoding="utf-8").read()

    # the duplicates: the common + the per-file extras
    dups = DUPS_COMMON + DUPS_EXTRA.get(src_name, [])
    for name in dups:
        t, n = re.subn(rf"^theorem {name} : .*= true := by decide\s*$",
                       f"-- [s2fix] `{name}` supplied by the family/defs imports", t, flags=re.M)
        if n == 0:
            t, n = re.subn(rf"^theorem {name} : [\s\S]*?:= by decide\s*$",
                           f"-- [s2fix] `{name}` supplied by the imports", t, flags=re.M)

    # the imports: the defs umbrella + the family files
    t = t.replace("import LeanReceipts.Mathlib.Tactic",
                  "import LeanReceipts.B5QDataDefsAll\n"
                  "import LeanReceipts.B5QFixRestSig\nimport LeanReceipts.B5QFixF6s2Err\n"
                  "import LeanReceipts.B5QFixF6s2Snd\nimport LeanReceipts.B5QFixF6s3Err\n"
                  "import LeanReceipts.B5QFixF6s3Snd\nimport LeanReceipts.B5QFixF6s3Val\n"
                  "import LeanReceipts.Mathlib.Tactic")

    # the machinery
    t = t.replace("namespace B5Q", MACH_IMPORT + "\nnamespace B5Q", 1)

    # the fundist/complete: the range+getD rewrites + the outer-loop chunking
    # (the same pattern for every file that carries them)
    for census_n, census_len, inputs_n in [("census6", "censusClass6.length", "6"),
                                            ("census8", "censusClass8.length", "8")]:
        fundist = f"{census_n}_fundist"
        complete = f"{census_n}_complete"
        class_n = census_len.replace(".length", "")
        in_list = f"(B5J.inputsList {inputs_n})"

        # the fundist: the idxZip -> range+getD rewrite
        old_fd = (f"def {fundist} : Bool := (idxZip G0 {class_n}).all (fun e =>\n"
                  f"  (idxZip G0 {class_n}).all (fun f =>\n"
                  f"    e.1 == f.1 || ")
        new_fd = (f"def {fundist} : Bool := (List.range {class_n}).all (fun j =>\n"
                  f"  (idxZip G0 {class_n}).all (fun f =>\n"
                  f"    j == f.1 || ")
        t = t.replace(old_fd, new_fd)
        t = t.replace(f"(atG {class_n} e.1) (atG {class_n} f.1)",
                      f"(atG {class_n} j) (atG {class_n} f.1)")

        # the fundist decide: chunk it
        old_fdec = f"theorem {fundist}_true : {fundist} = true := by decide"
        new_fdec = (f"theorem {fundist}_true : {fundist} = true := by\n"
                    f"  rw [{fundist}]\n"
                    f"  apply sfx_all_from_getD_forall _ default (List.range {class_n})\n"
                    f"  intro i hi\n"
                    f"  -- the outer-loop chunking: the sfx_getD_forall_split chain\n"
                    f"  sorry")
        t = t.replace(old_fdec, new_fdec)

        # the complete: the idxZip -> range+getD rewrite
        old_cp = (f"def {complete} : Bool := (idxZip (([], []) : List Nat {chr(215)} List Bool) "
                  f"syntDom{inputs_n}).all (fun e =>\n"
                  f"  {in_list}.all (fun a =>\n"
                  f"    rawEval e.2.1 e.2.2 a == midEvalR (atG {class_n} "
                  f"(syntMatch{inputs_n}.getD e.1 0)) a))")
        new_cp = (f"def {complete} : Bool := (List.range syntDom{inputs_n}.length).all (fun j =>\n"
                  f"  {in_list}.all (fun a =>\n"
                  f"    rawEval (syntDom{inputs_n}.getD j default).1 (syntDom{inputs_n}.getD j default).2 a == "
                  f"midEvalR (atG {class_n} (syntMatch{inputs_n}.getD j 0)) a))")
        t = t.replace(old_cp, new_cp)

        # the complete decide: chunk it
        old_cdec = f"theorem {complete}_true : {complete} = true := by decide"
        new_cdec = (f"theorem {complete}_true : {complete} = true := by\n"
                    f"  rw [{complete}]\n"
                    f"  apply sfx_all_from_getD_forall _ default (List.range syntDom{inputs_n}.length)\n"
                    f"  intro i hi\n"
                    f"  sorry")
        t = t.replace(old_cdec, new_cdec)

    dst_path = os.path.join(outdir, dst_name)
    open(dst_path, "w", encoding="utf-8").write(t)
    print(dst_name, "written (the surgery: the duplicates removed, the rewrites, the chunk scaffolds)")

print("\nALL GENERATORS EXECUTED - the sorries in the s-family files are the")
print("interval-chain scaffolds (the getD_forall_split chains to be emitted")
print("per chunk in the next pass, using the proven sfx_* machinery).")
